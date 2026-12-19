import RingIntegral

/-! Exact descent to a finite quotient for a fixed integer numerator.
No primality or coprimality condition is needed. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
variable {A X K : Type} {L : List A}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {D r : Int} {q : Nat}

omit [Laws K] in
private theorem denomNe (hz : IntegerMap z) (size : D*r = (q:Int)+1) : z D ≠ 0 := by
  intro zero
  have : D = 0 := hz.inj _ _ (zero.trans hz.zero.symm)
  rw [this,Int.zero_mul] at size
  omega

theorem ringLift (hz : IntegerMap z)
    (size : D*r = (q:Int)+1) (H : Tensor A X Int) :
    Realizes L (fun w => residue q (H w)) →
      ∃ Z G : Tensor A X K, (∀ w, z D * (Z w + G w) = z (H w)) ∧
        (∀ w, Multiple z r (G w)) ∧ Realizes L Z := by
  rw [residue_iff]
  rintro ⟨U,slots,eq⟩
  have nz := denomNe hz size
  obtain ⟨v,inv⟩ := divide _ 1 nz
  let t := fun w => Classical.choose (eq w)
  refine ⟨_,fun w => z (r * t w),?_,fun w => ⟨_,rfl⟩,
    (realize_map z hz.zero hz.add hz.mul slots).times v⟩
  intro w
  have val : H w - U w = D * (r * t w) := by
    rw [← Int.mul_assoc,size]
    exact Classical.choose_spec (eq w)
  rw [dist,← mulA,mulC (z D) v,← inv,mulC 1,mulO,← hz.mul,← val,hz.sub,addC,subAdd]

/-- An integer array H is read at denominator D, with errors in rℤ.
The ring modulus is D*r. The axes need not be finite. -/
theorem ringLiftIff (hz : IntegerMap z) (rat : RationalScalars z)
    (l : List X) (nd : l.Nodup) (all : ∀ x, x ∈ l)
    (size : D*r = (q:Int)+1) (H : Tensor A X Int) :
    Realizes L (fun w => residue q (H w)) ↔
      ∃ Z G : Tensor A X K, (∀ w, z D * (Z w + G w) = z (H w)) ∧
        (∀ w, Multiple z r (G w)) ∧ Realizes L Z := by
  refine ⟨ringLift hz size H,?_⟩
  rw [residue_iff]
  rintro ⟨Z,G,obs,err,slots⟩
  let t := fun w => Classical.choose (err w)
  let U := fun w => H w - D * (r * t w)
  have same : (fun w => z (U w)) = fun w => z D * Z w := by
    funext w
    have e : G w = z (r * t w) := Classical.choose_spec (err w)
    rw [show U w = H w - D * (r * t w) from rfl,hz.sub,← obs w,dist,hz.mul,← e,addSub]
  refine ⟨U,(integralSlots hz rat l nd all U).mp (by rw [same]; exact slots.times _),?_⟩
  intro w
  exact ⟨t w,by rw [← size,Int.mul_assoc]; dsimp only [U]; omega⟩

end Layer
