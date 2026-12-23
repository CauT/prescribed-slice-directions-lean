import JointSpec
import RingResidue

/-! A decidable form of the arithmetic test, without a factorization. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip

theorem jointResidue {r : Int} {q : Nat} (eq : r = (q:Int)+1) :
    (∃ t : Int, r ∣ t*t-t+1) ↔ ∃ t : Fin (q+1), t*t + residue q 1 = t := by
  have test (n : Int) : r ∣ n*n-n+1 ↔
      residue q n * residue q n + residue q 1 = residue q n := by
    rw [eq,← residue_mul,← residue_add,residue_eq,← Int.dvd_def,
      show n*n+1-n = n*n-n+1 by omega]
  constructor
  · rintro ⟨n,t⟩
    exact ⟨_,(test n).mp t⟩
  rintro ⟨n,t⟩
  exact ⟨n.val,(test _).mpr (by rw [residue_rep]; exact t)⟩

end Layer
