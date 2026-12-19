import StarProbe
import StripPower

/-! Convert the integer hypotheses to the scale used by a projection.
No field extension or root hypothesis is needed at precision one. -/
namespace Star
open Diagonal Diagonal.Laws Bands
variable {A X K : Type}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {c : X} {z : Int → K} {m : Int} {b h : Nat} {Z G : Tensor A X K}

theorem arEntries (hz : IntegerMap z) (ok : Admissible z m b h c Z G) :
    (∀ t, Multiple z (m^h) (Z (fun _ => t) - 1)) ∧
    (∀ y, ∀ i j, y i ≠ y j → ¬ Allowed c y → Multiple z (m^h) (Z y)) := by
  have diff (y) (v : K) (eq : Z y + G y = v) : Multiple z (m^h) (Z y - v) := by
    obtain ⟨k, hk⟩ := ok.2.1 y
    refine ⟨0-k, ?_⟩
    have sub : Z y = v - G y := by rw [← eq, addSub]
    rw [sub, subSwap, subS, hk, Int.mul_sub, Int.mul_zero, hz.sub, hz.zero]
  refine ⟨fun t => diff (fun _ => t) 1 (ok.2.2.1 t), ?_⟩
  intro y i j ne no
  have eq : Z y + G y = 0 := Classical.byContradiction
    (fun nz => no (ok.2.2.2 y i j ne nz))
  simpa only [subZ] using diff y 0 eq

omit [Laws K] in
theorem arPower (hz : IntegerMap z) (hm : 2 ≤ m) (b : Nat) : z (m^b) ≠ 0 :=
  fun eq => Int.ne_of_gt (intPowerPos hm b) (hz.inj _ _ (eq.trans hz.zero.symm))

theorem arithmetic (hz : IntegerMap z) (hm : 2 ≤ m) (ok : Admissible z m b h c Z G)
    {k : Nat} (gt : k < h) : Profile (Multiple z m) (z (m^b)) (z (m^k)) c Z := by
  have tiny (x) (hx : Multiple z (m^h) x) : Tiny (Multiple z m) (z (m^k)) x := by
    obtain ⟨u,eq⟩ := hx
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le gt
    refine ⟨z (m * (m^t*u)),⟨_,rfl⟩,?_⟩
    rw [eq,show h = k+1+t by omega,intPowerAdd,Int.pow_succ,← hz.mul,
        Int.mul_assoc,Int.mul_assoc]
  obtain ⟨diag,off⟩ := arEntries hz ok
  refine ⟨multipleNoise hz hm,?_,fun t => tiny _ (diag t),
    fun y i j ne no => tiny _ (off y i j ne no)⟩
  intro y
  obtain ⟨u,hu⟩ := ok.1 y
  rw [hu]
  exact safeInt hz m _

end Star
