import LayerSpec
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat}

noncomputable def powZ (z : Int → K) (m : Int) (i : Int) : K :=
  if ex : ∃ u, z (m^(-i).toNat) * u = z (m^i.toNat) then Classical.choose ex else 0

theorem cancelL {r x y : K} (nr : r ≠ 0) (e : r*x = r*y) : x = y := by
  obtain ⟨t,ht⟩ := divide r 1 nr
  have f := congrArg (fun v => t*v) e
  dsimp only at f
  rwa [← mulA,← mulA,← ht,mulC 1,mulO,mulC 1,mulO] at f

theorem powZ_rule (hz : IntegerMap z) (hm : 2 ≤ m) (i : Int) (p q : Nat)
    (eq : i = (p:Int) - q) : z (m^q) * powZ z m i = z (m^p) := by
  have e : z (m^(-i).toNat) * powZ z m i = z (m^i.toNat) := by
    obtain ⟨u,hu⟩ := divide (z (m^(-i).toNat)) (z (m^i.toNat)) (arPower hz hm _)
    have ex : ∃ u, z (m^(-i).toNat) * u = z (m^i.toNat) := ⟨u,by rw [mulC,← hu]⟩
    rw [powZ,dif_pos ex]; exact Classical.choose_spec ex
  have := Int.toNat_sub_toNat_neg i
  apply cancelL (arPower hz hm (-i).toNat)
  rw [swap,e,← hz.mul,← hz.mul,← intPowerAdd,← intPowerAdd,
    show q + i.toNat = (-i).toNat + p by omega]

theorem powZ_nat (hz : IntegerMap z) (hm : 2 ≤ m) (n : Nat) : powZ z m n = z (m^n) := by
  have e := powZ_rule hz hm n n 0 (by omega)
  rwa [Int.pow_zero,hz.one,mulC,mulO] at e

theorem powZ_zero (hz : IntegerMap z) (hm : 2 ≤ m) : powZ z m 0 = 1 := by
  simpa [Int.pow_zero,hz.one] using powZ_nat hz hm 0

theorem powZ_mul (hz : IntegerMap z) (hm : 2 ≤ m) (i j : Int) :
    powZ z m i * powZ z m j = powZ z m (i+j) := by
  have := Int.toNat_sub_toNat_neg i
  have := Int.toNat_sub_toNat_neg j
  apply cancelL (arPower hz hm ((-i).toNat+(-j).toNat))
  rw [powZ_rule hz hm (i+j) (i.toNat+j.toNat) _ (by omega),intPowerAdd,hz.mul,
      mulA,swap (z _) (powZ _ _ i),← mulA,
      powZ_rule hz hm i i.toNat _ (by omega),powZ_rule hz hm j j.toNat _ (by omega),
      intPowerAdd,hz.mul]

theorem powZ_den (hz : IntegerMap z) (hm : 2 ≤ m) {i : Int} {n : Nat} (le : -(n:Int) ≤ i) :
    ∃ t : Int, z (m^n) * powZ z m i = z t :=
  ⟨_,powZ_rule hz hm i (i+n).toNat n (by rw [Int.toNat_of_nonneg (by omega)]; omega)⟩

theorem powZ_mult (hz : IntegerMap z) (hm : 2 ≤ m) {i : Int} {n : Nat} (le : (n:Int) ≤ i) :
    Multiple z (m^n) (powZ z m i) := by
  have := Int.toNat_of_nonneg (show 0 ≤ i-n by omega)
  refine ⟨m^(i-n).toNat,?_⟩
  rw [← intPowerAdd,← powZ_nat hz hm,show ((n+(i-n).toNat:Nat):Int) = i by omega]

theorem powZ_ne (hz : IntegerMap z) (hm : 2 ≤ m) (i : Int) : powZ z m i ≠ 0 := by
  intro e
  have w := powZ_mul hz hm (-i) i
  rw [e,mulZ,show -i+i=0 by omega,powZ_zero hz hm] at w
  exact Laws.ne w.symm

end Layer
