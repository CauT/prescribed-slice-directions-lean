"""Rebuild the supplement in isolation using Lean 4.11.0 and Python 3.10+."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "src"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^import (\w+)$", re.M)
THEOREM = re.compile(r"^[ \t]*(?:@\[[^\]\n]*\][ \t]+)*theorem[ \t]+([\w.']+)", re.M)


def check_messages(output):
    names = set()
    for line in output.splitlines():
        msg = json.loads(line)
        match = re.fullmatch(
            r"'([\w.']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
            msg["data"].strip(), flags=re.S,
        )
        if not match or msg["severity"] != "information":
            raise SystemExit(line)
        used = {x.strip() for x in (match[2] or "").split(",") if x.strip()}
        if used - ALLOWED or match[1] in names:
            raise SystemExit(line)
        names.add(match[1])
    return names


def build(lean, work):
    env = dict(os.environ, LEAN_PATH=str(work))
    env.pop("LEAN_SRC_PATH", None)
    shutil.copyfile(ROOT / "lean-toolchain", work / "lean-toolchain")

    def run(*args):
        proc = subprocess.run([lean, *args], cwd=work, env=env, text=True,
                              encoding="utf-8", capture_output=True)
        if proc.returncode or proc.stderr.strip():
            raise SystemExit(proc.stderr + proc.stdout[:4000])
        return proc.stdout

    version = run("--version")
    if "version 4.11.0," not in version or "ec3042d94bd1" not in version:
        raise SystemExit("Expected Lean 4.11.0 (ec3042d94bd1), got " + version)
    lib = Path(run("--print-libdir").strip()).resolve()
    built = set()
    declarations = set()

    def compile_module(name):
        if name in built or name == "Std":
            return
        path = work / (name + ".lean")
        source = (SRC / path.name).read_text(encoding="utf-8")
        if re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe)\b", source):
            raise SystemExit(f"Unexpected proof construct in {name}")
        imports = IMPORT.findall(source)
        for dep in imports:
            compile_module(dep)
        path.write_text(source, encoding="utf-8")
        expected = {lib / "Init.olean"}
        for dep in imports:
            expected.add((lib if dep == "Std" else work) / (dep + ".olean"))
        actual = {Path(p).resolve() for p in run("--deps", path.name).splitlines()}
        if actual != expected:
            raise SystemExit(f"Unexpected import paths in {name}: {actual ^ expected}")
        messages = run("--trust=0", "-DwarningAsError=true", "--json",
                       "-o", name + ".olean", path.name)
        checked = check_messages(messages)
        if name == "Audit":
            if checked != declarations:
                raise SystemExit(f"Axiom audit mismatch: {declarations ^ checked}")
        elif name != "Statements":
            # Each proof module declares its public theorems in a single namespace.
            namespaces = re.findall(r"^namespace +([\w.']+)", source, re.M)
            if len(namespaces) != 1:
                raise SystemExit(f"Check namespaces of {name}")
            declarations.update(namespaces[0] + "." + t for t in THEOREM.findall(source))
        built.add(name)

    compile_module("RefinementTheorems")
    count = len(built)
    compile_module("Statements")
    compile_module("Audit")
    if built != {p.stem for p in SRC.glob("*.lean")}:
        raise SystemExit("The import graph does not cover every source file.")
    examples = len(re.findall(r"^example\b", (work / "Statements.lean").read_text(encoding="utf-8"), re.M))
    if (count, examples, len(declarations)) != (123, 56, 651):
        raise SystemExit("Unexpected coverage for the paper revision.")
    print(f"Verified {count} modules, {examples} statement checks and {len(declarations)} theorem audits.")


if __name__ == "__main__":
    executable = shutil.which(os.environ.get("LEAN", "lean"))
    if not executable:
        raise SystemExit("Put Lean 4.11.0 on PATH or set LEAN to the executable.")
    with TemporaryDirectory() as tmp:
        build(os.path.abspath(executable), Path(tmp).resolve())
