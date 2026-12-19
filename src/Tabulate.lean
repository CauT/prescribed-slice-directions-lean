import Std

/-! Finite lists of functions and reindexing by an involution. -/

/-- Lean 4.11 Std has no List.Perm. Use the usual adjacent-swap presentation. -/
inductive List.Perm {α : Type} : List α → List α → Prop where
  | nil : Perm [] []
  | cons (x : α) {l r : List α} : Perm l r → Perm (x :: l) (x :: r)
  | swap (x y : α) (l : List α) : Perm (y :: x :: l) (x :: y :: l)
  | trans {l m r : List α} : Perm l m → Perm m r → Perm l r

namespace Tabulate

def FiniteList (P : Type) := ∃ l : List P, l.Nodup ∧ ∀ x, x ∈ l

variable {P Y : Type}

/-- Remove repetitions from a covering list. -/
theorem fromCover (l : List P) (cover : ∀ x, x ∈ l) : FiniteList P := by
  have trim (xs : List P) : ∃ ys : List P, ys.Nodup ∧ ∀ x ∈ xs, x ∈ ys := by
    induction xs with
    | nil => exact ⟨[], List.nodup_nil, fun _ h => h⟩
    | cons x xs ih =>
      obtain ⟨ys, nd, sub⟩ := ih
      by_cases hit : x ∈ ys
      · refine ⟨ys, nd, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | mem
        · exact hit
        · exact sub y mem
      · refine ⟨x :: ys, List.nodup_cons.mpr ⟨hit, nd⟩, ?_⟩
        intro y hy
        exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (sub y))
  obtain ⟨ys, nd, sub⟩ := trim l
  exact ⟨ys, nd, fun x => sub x (cover x)⟩

/-- Starting from a single function, vary its values at the listed inputs. -/
theorem tables (start : P → Y) (ys : List Y) (all : ∀ y, y ∈ ys) (ps : List P) :
    ∃ fs : List (P → Y), ∀ f : P → Y, ∃ g ∈ fs, ∀ p ∈ ps, g p = f p := by
  letI := Classical.typeDecidableEq P
  induction ps with
  | nil =>
    exact ⟨[start], fun _ => ⟨start, List.mem_singleton_self _, fun p h =>
      False.elim (List.not_mem_nil p h)⟩⟩
  | cons i ps ih =>
    obtain ⟨fs, hfs⟩ := ih
    let put (y : Y) (g : P → Y) (p : P) := if p = i then y else g p
    refine ⟨ys.bind (fun y => fs.map (put y)), ?_⟩
    intro f
    obtain ⟨g, hg, eq⟩ := hfs f
    refine ⟨put (f i) g, List.mem_bind.mpr ⟨f i, all _, List.mem_map.mpr ⟨g, hg, rfl⟩⟩, ?_⟩
    intro p hp
    by_cases hi : p = i
    · subst p
      exact if_pos rfl
    · exact (if_neg hi).trans (eq p ((List.mem_cons.mp hp).resolve_left hi))

/-- Covers both an empty domain and an empty codomain. -/
theorem arrow (hp : FiniteList P) (hy : FiniteList Y) : FiniteList (P → Y) := by
  by_cases inhabited : Nonempty (P → Y)
  · obtain ⟨start⟩ := inhabited
    obtain ⟨ps, _, cp⟩ := hp
    obtain ⟨ys, _, cy⟩ := hy
    obtain ⟨fs, hfs⟩ := tables start ys cy ps
    apply fromCover fs
    intro f
    obtain ⟨g, hg, eq⟩ := hfs f
    have same : g = f := funext fun p => eq p (cp p)
    exact same ▸ hg
  · exact ⟨[], List.nodup_nil, fun f => False.elim (inhabited ⟨f⟩)⟩

theorem fin (n : Nat) : FiniteList (Fin n) := by
  induction n with
  | zero => exact ⟨[], List.nodup_nil, fun x => Fin.elim0 x⟩
  | succ n ih =>
    obtain ⟨xs, _, all⟩ := ih
    apply fromCover (0 :: xs.map Fin.succ)
    intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · exact List.mem_cons.mpr (.inl rfl)
    · exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨i, all i, rfl⟩))

theorem permRefl (l : List P) : l.Perm l := by
  induction l with
  | nil => exact .nil
  | cons x _ ih => exact .cons x ih

theorem permErase [DecidableEq P] (x : P) (l : List P) (mem : x ∈ l) :
    (x :: l.erase x).Perm l := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil x mem)
  | cons y ys ih =>
    by_cases eq : x = y
    · subst y
      rw [List.erase_cons_head]
      exact permRefl _
    · rw [List.erase_cons_tail (show ¬ (y == x) = true from fun h => eq (eq_of_beq h).symm)]
      exact .trans (.swap y x _) (.cons y (ih ((List.mem_cons.mp mem).resolve_left eq)))

/-- Two lists without repetitions are permutations if they have the same members. -/
theorem permExt (l r : List P) (nl : l.Nodup) (nr : r.Nodup)
    (same : ∀ x, x ∈ l ↔ x ∈ r) : l.Perm r := by
  letI := Classical.typeDecidableEq P
  induction l generalizing r with
  | nil =>
    have empty : r = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun x h => List.not_mem_nil x ((same x).mpr h))
    rw [empty]
    exact .nil
  | cons x xs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nl
    have hx := (same x).mp (List.mem_cons.mpr (.inl rfl))
    refine .trans (.cons x (ih (r.erase x) nd (nr.erase x) ?_)) (permErase x r hx)
    intro y
    rw [nr.mem_erase_iff, ← same y, List.mem_cons]
    by_cases eq : y = x
    · subst y
      simp [fresh]
    · simp [eq]

theorem reindex (l : List P) (nd : l.Nodup) (all : ∀ x, x ∈ l)
    (f : P → P) (inv : ∀ x, f (f x) = x) : (l.map f).Perm l := by
  apply permExt _ _ _ nd
  · intro x
    exact ⟨fun _ => all x, fun _ => List.mem_map.mpr ⟨f x, all _, inv x⟩⟩
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {x y} ne eq =>
      ne ((inv x).symm.trans ((congrArg f eq).trans (inv y)))) nd

end Tabulate
