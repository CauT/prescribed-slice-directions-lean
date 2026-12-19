import PureLower

namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1]
variable {z : Int → K} {m : Int} {a h d n : Nat}
variable [Laws K]

/-- Pure single-star witnesses up to the exact threshold, including the boundary n=d. -/
theorem realizeSolo (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h) (hd : 3 ≤ d)
    (hn : 2 ≤ n) (c : Fin n) (ok : h ≤ _root_.Profile.sigma d n a) :
    ∃ Z G : Tensor (Fin d) (Fin n) K, Uses (n-1) Z ∧ SingleSupport z m a h c Z G := by
  obtain ⟨Z,G,good,opt⟩ := (pureMinimum hz hm hh hd hn a c).2
  rw [if_pos ok] at opt
  exact ⟨Z,G,opt.1,good⟩

end Layer
