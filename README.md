# Prescribed slice directions for arithmetic perturbations of diagonal tensors

Lean 4 proofs accompanying the paper by **Lingyong Dong**, Harbin Institute of Technology.

The two main theorems characterize which lists of slice directions can occur when a perturbation of a diagonal tensor saves one slice. The first permits a separate denominator bound for each set of ordinary positions. The second allows only one distinguished position in an off-diagonal word. The examples in Section 9 explain why fixing the tensor changes the question. Section 11 determines how much divisibility can be imposed on entries with several stars and when a single tensor admits two different lists of directions.

## Read the proofs

Start with the [independent statements](src/Statements.lean) or the theorem index below. The entry module [RefinementTheorems](src/RefinementTheorems.lean) imports the results used in the paper. In particular, [ProfileTheorems](src/ProfileTheorems.lean) and [AxisTheorems](src/AxisTheorems.lean) contain the two classifications. [AxisTable](src/AxisTable.lean) removes the choice of an axis in the boundary criterion.

## Verify locally

Use Python 3.10 or later and Lean 4.11.0 (release `ec3042d94bd1`). Only the standard libraries of Python and Lean are needed. The [toolchain file](lean-toolchain) selects this version for elan users. With `lean` on your PATH, run the following commands.

```sh
git clone https://github.com/CauT/prescribed-slice-directions-lean.git
cd prescribed-slice-directions-lean
python3 verify.py
```

To select a specific executable, set the environment variable `LEAN` to its absolute path. The verifier copies the sources into a new temporary directory, checks where each import resolves and compiles with `--trust=0 -DwarningAsError=true`. A successful run reports

```text
Verified 123 modules, 56 statement checks and 651 theorem audits.
```

[Audit.lean](src/Audit.lean) queries the axioms of every public theorem in the entry module and its import closure. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The statement checks elaborate separate formulations of the paper's assertions against those theorems.

## Correspondence with the paper

The names below are in namespace `Layer`. Paper axes start at 1. Lean axes start at 0. The three entries of an ordered Lean list such as `[0,0,1]` name axes, corresponding to counts $(2,1,0)$ for order three and $(2,1,0,0)$ for order four.

| Paper result | Lean declarations |
|---|---|
| Maximality of the support in Section 1 | [`budgetBound`](src/ProfileTheorems.lean#L161), [`fullAbove`](src/ProfileTheorems.lean#L173), [`maximalSupport`](src/MaximalSupport.lean#L37) |
| Theorem 1, lower bound and both directions of the list criterion | [`profileLower`](src/ProfileCore.lean#L55), [`directionClassification`](src/ProfileTheorems.lean#L23) |
| Existence with prescribed counts and redistribution | [`exactDirections`](src/ProfileTheorems.lean#L50), [`redistribute`](src/ProfileTheorems.lean#L102), [`Realizes.reorder`](src/FixedObstruction.lean#L15) |
| Pivot partition, comparison of double stars and integer costs | [`setup`](src/LayerPick.lean#L12), [`Bench.adj`](src/LayerPair.lean#L157), [`roundPairs`](src/GraphRound.lean#L51), [`forestDirections`](src/ProfileTheorems.lean#L121) |
| Construction with simultaneous multiplicities | [`buildRich`](src/BuildSeeds.lean#L91), [`realizePattern`](src/BuildMain.lean#L99), [`finishBuild`](src/BuildSpan.lean#L187) |
| Theorem 2, prescribed directions and redistribution | [`axisSupport_words`](src/AxisAdapter.lean#L50), [`axisClassification`](src/AxisTheorems.lean#L60), [`axisTable_iff`](src/AxisTable.lean#L48), [`axisRedistribute`](src/AxisTheorems.lean#L81) |
| Theorem 2, necessity and the one-unused-axis boundary | [`axisNecessary`](src/AxisLower.lean#L277), [`axisCornerCost`](src/AxisLower.lean#L84), [`axisEndpointTable`](src/AxisTable.lean#L122) |
| Corollary 3, integral entries versus vanishing | [`axisIntegral_words`](src/AxisAdapter.lean#L103), [`axisIntegralAll`](src/AxisGap.lean#L131), [`axisLowGap`](src/AxisGap.lean#L150), [`axisCutoffs`](src/AxisGap.lean#L188) |
| Corollary 3, the boundary $U=h$, maximum gap and equality | [`axisTestAFails`](src/AxisTable.lean#L15), [`axisCapGap`](src/AxisGap.lean#L211), [`axisMaxGap`](src/AxisGap.lean#L244) |
| Opening example with four axes | [`axisCornerFour`](src/AxisExample.lean#L10), [`axisFourExample`](src/AxisTheorems.lean#L108), [`axisGap`](src/AxisGap.lean#L165), [`axisMinimum`](src/AxisTheorems.lean#L94) |
| Section 6, existence and the forced odd entry modulo $2^{19}$ | [`ringCornerFour`](src/RingDirections.lean#L50), [`ringCornerOdd`](src/RingDirections.lean#L77) |
| Corollary 4, layer formula and two denominators | [`profileMinimum`](src/ProfileTheorems.lean#L85), [`possible_mono`](src/GraphDirections.lean#L280), [`stableMinimum`](src/ProfileTheorems.lean#L92), [`stratifiedMinimum`](src/ProfileTheorems.lean#L114), [`jumpWitness`](src/ProfileTheorems.lean#L142), [`sharpDirections`](src/ProfileTheorems.lean#L37) |
| Corollary 5, sorted budgets and the uniform case | [`axisFree`](src/AxisFormula.lean#L156), [`axisTopSum_max`](src/AxisFormulaSum.lean#L110), [`axisMinimum`](src/AxisTheorems.lean#L94), [`axisThreshold_uniform`](src/AxisFormula.lean#L203), [`axisSupport_uniform`](src/AxisAdapter.lean#L82) |
| Proposition 6, individual words using every label | [`alphabetForced`](src/AlphabetLower.lean#L18), [`alphabetDirections`](src/AlphabetTheorems.lean#L19), [`alphabetMinimum`](src/AlphabetTheorems.lean#L54), [`alphabetThreeDirections`](src/AlphabetTheorems.lean#L30) |
| Proposition 7, all shortest lists and the ranks of two lifts | [`axisFixedMinimum`](src/AxisWitness.lean#L126), [`axisFixedDirections`](src/AxisRigid.lean#L167), [`axisFixedFull`](src/AxisWitness.lean#L140), [`axisSameResidue`](src/AxisWitness.lean#L181) |
| Order-three counterexample in Section 9 | [`fixedPureWitness`](src/FixedWitness.lean#L156), [`twoSectionsObstruct`](src/FixedObstruction.lean#L74), [`fixedPureThree`](src/ProfileTheorems.lean#L199) |
| Order-four counterexample in Section 9 | [`fourObstruction`](src/FixedFour.lean#L26), [`fixedFour`](src/FixedFour.lean#L256), [`fixedFourSameM`](src/ProfileTheorems.lean#L242) |
| Proposition 8, intermediate divisibility | [`midDirections`](src/MidTheorems.lean#L89), [`midNecessary`](src/MidLower.lean#L72), [`midSufficient`](src/MidTheorems.lean#L23) |
| Both endpoints and the jump for one active budget equal to the precision and all others zero | [`midIntegral`](src/RefinementEndpoints.lean#L11), [`midPure`](src/RefinementEndpoints.lean#L16), [`midLaw`](src/RefinementLaw.lean#L12), [`midOnePeak`](src/RefinementLaw.lean#L27) |
| Proposition 9, two lists on one tensor | [`jointDirections`](src/JointTheorems.lean#L27), [`jointGeometry`](src/JointGeo.lean#L11), [`JointBox.localRoot`](src/JointLocal.lean#L63), [`jointPatch`](src/JointPatch.lean#L189) |
| Common construction, third list and finite arithmetic test | [`jointBuild`](src/JointBuild.lean#L151), [`jointTriple`](src/JointTheorems.lean#L39), [`jointFinite`](src/RefinementTheorems.lean#L16) |

### Checking Section 11

For Proposition 8, `MidSupport` applies the multiple-star condition to $M=Z+G$. The threshold in `midDirections` uses natural-number subtraction, so the last difference is its positive part. The active axes form a list of distinct elements of length $d-1$. Only their budgets are capped at $h$. The parameter $l$ is any axis attaining the least active budget. The theorem `midLaw` includes $b=0$ and its exceptional case.

For Proposition 9, `jointDirections` quantifies the two lists over one tensor. Its proof derives the projected section equations from the decompositions and lifts the resulting local congruences to an integer root. The Lean proof combines local solutions using idempotents modulo $m^h$. The paper gives the corresponding prime-power argument. The formal criterion ends at the integer congruence. The subsequent characterization of its solutions by prime factors is proved in the paper.

The final examples in [Statements.lean](src/Statements.lean) check the common witness at modulus 7 and its impossibility at modulus 9, with all budgets equal to $h$.
