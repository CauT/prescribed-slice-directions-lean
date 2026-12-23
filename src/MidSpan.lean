import MidSpec

/-! The error module requires precision h away from the allowed cells
and the smaller precision b on cells containing several stars. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d h b : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int}
variable {a : A → Nat} {c : X} {o : X → A} {R : X → X → K}
variable {w : A → X} {u v : K} {T : Tensor A X K}

def MidPay (z : Int → K) (m : Int) (a : A → Nat) (b h : Nat) (c : X)
    (w : A → X) (u : K) : Prop :=
  Pure.Pay z m a b c w u ∧ (¬ OpenCell c w → Multiple z (m^h) u)

abbrev MidCan (z : Int → K) (m : Int) (a : A → Nat) (b h : Nat) (c : X)
    (o : X → A) (R : X → X → K) := SliceSpan (MidPay z m a b h c) c o R

theorem midZero (hz : IntegerMap z) : MidPay z m a b h c w 0 :=
  ⟨Pure.payZero hz,fun _ => ⟨0,by rw [Int.mul_zero,hz.zero]⟩⟩

omit [Laws K] [Mul K] [Add K] [Sub K] [OfNat K 0] [OfNat K 1] in
theorem midDiv (bh : b ≤ h) (p : Multiple z (m^h) u) : Multiple z (m^b) u := by
  obtain ⟨k,hk⟩ := p
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le bh
  exact ⟨m^q*k,by rw [hk,hq,intPowerAdd,Int.mul_assoc]⟩

omit [Laws K] in
theorem midMulti (hz : IntegerMap z) (bh : b ≤ h) (p : Multiple z (m^h) u) :
    MidPay z m a b h c w u :=
  ⟨Pure.payMulti hz (midDiv bh p),fun _ => p⟩

theorem MidPay.add (hz : IntegerMap z)
    (p : MidPay z m a b h c w u) (q : MidPay z m a b h c w v) :
    MidPay z m a b h c w (u+v) := by
  refine ⟨Pure.Pay.add hz p.1 q.1,?_⟩
  intro closed
  obtain ⟨t,rfl⟩ := p.2 closed
  obtain ⟨k,rfl⟩ := q.2 closed
  exact ⟨t+k,by rw [Int.mul_add,hz.add]⟩

theorem MidPay.sub (hz : IntegerMap z)
    (p : MidPay z m a b h c w u) (q : MidPay z m a b h c w v) :
    MidPay z m a b h c w (u-v) := by
  refine ⟨Pure.Pay.sub hz p.1 q.1,?_⟩
  intro closed
  obtain ⟨t,rfl⟩ := p.2 closed
  obtain ⟨k,rfl⟩ := q.2 closed
  exact ⟨t-k,by rw [Int.mul_sub,hz.sub]⟩

omit [Laws K] [OfNat K 0] [OfNat K 1] in
theorem midEmbed (bh : b ≤ h) (strict : Pure.Can z m a h c o R T) :
    MidCan z m a b h c o R T := by
  induction strict with
  | pay hp =>
    exact .pay fun v => ⟨⟨(hp v).1,fun no => midDiv bh ((hp v).2 no)⟩,
      fun no => (hp v).2 (fun e => no e.1)⟩
  | row x hx g hg => exact .row x hx g hg
  | add _ _ hf hg => exact .add hf hg
  | sub _ _ hf hg => exact .sub hf hg

theorem midFinish (hz : IntegerMap z) (labels : List X) (nd : (c::labels).Nodup)
    (all : ∀ x, x ∈ c::labels) (start : A)
    (work : ∀ x, MidCan z m a b h c o R (atom x)) :
    ∃ Z G : Tensor A X K, MidSupport z m a b h c Z G ∧ Realizes (labels.map o) Z := by
  let D : Tensor A X K := fun w => total (fun x => atom x w) (c::labels)
  have can : MidCan z m a b h c o R D := by
    dsimp only [D]
    generalize c::labels = xs
    induction xs with
    | nil => exact .pay fun _ => midZero hz
    | cons x xs ih => exact .add (work x) ih
  obtain ⟨g,away,err⟩ := can.collect (midZero hz) (MidPay.add hz) (MidPay.sub hz) labels nd all
  let Z := Weave o R g labels
  let G := fun w => if OpenCell c w then 0 else D w - Z w
  have eq (w) : D w = atom (w start) w := uniqueSum (c::labels) nd _ (all _) _ (by
    intro y ne
    exact if_neg fun bad => ne (bad start).symm)
  have good (w) : Z w + (D w - Z w) = D w := by rw [addC,subAdd]
  refine ⟨Z,G,⟨?_,?_,?_⟩,Weave.realizes labels R away⟩
  · intro w; dsimp only [G]
    split
    · exact ⟨0,by rw [Int.mul_zero,hz.zero]⟩
    · exact (err w).2 ‹_›
  · intro x
    have no : ¬ OpenCell c (fun _ : A => x) := by rintro ⟨⟨_,_,ne⟩,_⟩; exact ne rfl
    rw [show G (fun _ => x) = _ from if_neg no,good,eq,atom]
    exact if_pos (fun _ => rfl)
  intro w i j ne live
  have zer : D w = 0 := by
    rw [eq,atom]; exact if_neg fun same => ne ((same i).trans (same j).symm)
  have op : OpenCell c w := Classical.byContradiction fun no =>
    live (by rw [show G w = _ from if_neg no,good,zer])
  have pay : Pure.Pay z m a b c w (Z w) := by
    have t := Pure.Pay.sub hz (show Pure.Pay z m a b c w (D w) by rw [zer]; exact Pure.payZero hz)
      (err w).1
    rwa [peel] at t
  rw [show G w = _ from if_pos op,addZ]
  exact ⟨op.2,fun k hk _ => pay.1 k hk,fun ns => pay.2 fun e => ns e.2⟩

end Layer
