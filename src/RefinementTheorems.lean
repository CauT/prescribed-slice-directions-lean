import RefinementLaw
import JointTheorems
import JointResidue

/-! Entry point for the paper, including Propositions 8 and 9.
See midDirections and midLaw for the intermediate threshold, jointDirections
for the common-witness criterion, and jointTriple for its construction. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat} {a : Fin 3 → Nat}

/-- A finite version of the simultaneous test. It can be checked by enumerating
the residues, independently of the coefficient field. -/
theorem jointFinite (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (cap : ∀ i, a i ≤ h) (c : Fin 4) {q : Nat} (eq : m^h = (q:Int)+1) :
    (∃ Z G : JTensor K, AxisSupport z m a h c Z G ∧ Realizes [0,0,1] Z ∧ Realizes [0,1,1] Z) ↔
    (∀ i, a i = h) ∧ ∃ t : Fin (q+1), t*t + residue q 1 = t := by
  rw [jointDirections hz hm hh cap c,jointResidue eq]

end Layer
