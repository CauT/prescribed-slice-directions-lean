import AxisSpan

/-! Unscaled numerators on the boundary have a single unoccupied axis.
We normalize the ordinary part of each row with the inverse pivot power.
The product has denominator at most the sum of the signed exponents,
even when some pivots have poles. -/
namespace Layer.Pure
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat} {c : X}
variable {a : A → Nat} {o : X → A} {R : X → X → K}
variable {S : List A} {x : A → X} {t : A → Int} {f : A → X → Prop} {b : A}

noncomputable def liftRow (z : Int → K) (m : Int) (h : Nat) (c : X)
    (x : A → X) (t : A → Int) (f : A → X → Prop) (i : A) (v : X) :=
  powZ z m (-(t i)) * stem z m h c (x i) 0 (f i) v

theorem liftRow_eq (hz : IntegerMap z) (hm : 2 ≤ m) {i : A} (xc : x i ≠ c) (v : X) :
    liftRow z m h c x t f i v - (if v = c then 1 else 0) =
      powZ z m (-(t i)) * stem z m h c (x i) (powZ z m (t i)) (f i) v := by
  unfold liftRow stem
  by_cases vc : v = c
  · rw [vc,if_neg xc.symm,if_neg xc.symm,if_pos rfl,if_pos rfl,if_pos rfl,subS,
        mulZ,distS,mulZ,powZ_mul hz hm,show -(t i) + t i = 0 by omega,powZ_zero hz hm]
  simp only [if_neg vc,subZ]

theorem liftProduct (hz : IntegerMap z) (hm : 2 ≤ m)
    (x : A → X) (t : A → Int) (f : A → X → Prop) (w : A → X) (S : List A) :
    ∃ k : Int, prod (fun i => liftRow z m h c x t f i (w i)) S =
      powZ z m (-(total t S)) * z k := by
  induction S with
  | nil => exact ⟨1,by rw [prod,total,Int.neg_zero,powZ_zero hz hm,hz.one,mulO]⟩
  | cons i S ih =>
    obtain ⟨q,step⟩ := ih
    have int : ∃ v, stem z m h c (x i) 0 (f i) (w i) = z v := by
      unfold stem
      split
      · exact ⟨1,hz.one.symm⟩
      split
      · exact ⟨0,by rw [hz.zero,subS]⟩
      split
      · exact ⟨_,by rw [← hz.zero,← hz.sub]⟩
      exact ⟨0,hz.zero.symm⟩
    obtain ⟨v,hv⟩ := int
    refine ⟨v*q,?_⟩
    rw [prod,step,liftRow,hv,total,mulA,swap (z v),← mulA,powZ_mul hz hm,hz.mul,
        show -(t i) + -(total t S) = -(t i + total t S) by omega]

theorem liftSupport {w : A → X} (nd : S.Nodup) (xc : ∀ i ∈ S, x i ≠ c)
    (live : prod (fun i => liftRow z m h c x t f i (w i)) S ≠ 0) :
    ∀ i ∈ S, w i ≠ c ∧ (w i = x i ∨ f i (w i)) := by
  intro i hi
  have ne := liveFactor nd _ live i hi
  constructor
  · intro e
    exact ne (by simp only [e,liftRow,stem,if_neg (xc i hi).symm,if_true,subS,mulZ])
  apply Classical.byContradiction
  intro no
  have neq : w i ≠ x i := fun e => no (.inl e)
  have miss : ¬ f i (w i) := fun e => no (.inr e)
  exact ne (by simp only [liftRow,stem,if_neg neq,if_neg miss,subS,ite_self,mulZ])

theorem cornerSet (nd : S.Nodup) (out : b ∉ S) {d : Nat}
    (eq : S.length + 1 = d) (size : ∀ T : List A, T.Nodup → T.length ≤ d) :
    ∀ i, i ≠ b → i ∈ S := by
  intro i ib
  apply Classical.byContradiction
  intro miss
  have le := size (i::b::S) (List.nodup_cons.mpr
    ⟨fun e => (List.mem_cons.mp e).elim ib miss,List.nodup_cons.mpr ⟨out,nd⟩⟩)
  simp only [List.length_cons] at le
  omega

theorem signedTotal (h : Nat) (a : A → Nat) (t : A → Int)
    (eq : ∀ i ∈ S, t i = (h:Int) - a i) :
    total t S = (↑(S.length*h):Int) - total a S := by
  induction S with
  | nil => simp [total]
  | cons i S ih =>
    rw [total,total,eq i (by simp),ih (fun j hj => eq j (List.mem_cons_of_mem _ hj)),
        List.length_cons,Nat.succ_mul]
    omega

/-- The right side of the telescope is the all-star atom itself. -/
theorem starPack (c : X) (nd : S.Nodup) :
    pack c S (fun _ v => if v = c then (1:K) else 0) = atom c := by
  funext w
  rw [pack,atom]
  by_cases all : ∀ i, w i = c
  · rw [if_pos all,if_pos (fun i _ => all i),prodUnit S _ (fun i _ => if_pos (all i))]
  split
  · next out =>
    obtain ⟨j,hj⟩ := Classical.not_forall.mp all
    have mem : j ∈ S := Classical.byContradiction (fun e => hj (out j e))
    exact Classical.byContradiction (fun bad => liveFactor nd _ bad _ mem (if_neg hj))
  · rfl

/-- Two disjoint ordinary supports suffice. This also covers a row that
uses a spare label from another occupied direction. -/
def Separated (S : List A) (x : A → X) (f : A → X → Prop) : Prop :=
  ∃ i ∈ S, ∃ j ∈ S, ∀ u, (u = x i ∨ f i u) → (u = x j ∨ f j u) → False

theorem liftPayOf (hz : IntegerMap z) (hm : 2 ≤ m) (nd : S.Nodup)
    (xc : ∀ i ∈ S, x i ≠ c)
    (out : b ∉ S) (full : ∀ i, i ≠ b → i ∈ S) (cost : total t S ≤ (a b:Int))
    (pair : Separated S x f) :
    Can z m a h c o R (pack c S (liftRow z m h c x t f)) := by
  apply SliceSpan.pay
  intro w
  rw [pack]
  split
  case isFalse => exact payZero hz
  case isTrue outside =>
    by_cases bad : prod (fun i => liftRow z m h c x t f i (w i)) S = 0
    · rw [bad]; exact payZero hz
    have live := liftSupport nd xc bad
    have bc := outside b out
    have rest (i : A) (ib : i ≠ b) : w i ≠ c := (live i (full i ib)).1
    refine ⟨?_,fun no => False.elim (no ⟨?_,b,bc,rest⟩)⟩
    · intro i hi
      have eq : i = b := Classical.byContradiction (fun ne => rest i ne hi)
      obtain ⟨q,pr⟩ := liftProduct (c:=c) (h:=h) hz hm x t f w S
      obtain ⟨r,ok⟩ := powZ_den hz hm (show -(a b:Int) ≤ -total t S by omega)
      exact ⟨r*q,by rw [eq,pr,← mulA,ok,hz.mul]⟩
    obtain ⟨i,hi,j,hj,sep⟩ := pair
    have ib : i ≠ b := fun e => out (e ▸ hi)
    have jb : j ≠ b := fun e => out (e ▸ hj)
    have diff : w i ≠ w j := fun e => sep (w j) (e ▸ (live i hi).2) (live j hj).2
    refine ⟨⟨i,j,diff⟩,⟨b,bc⟩,?_⟩
    intro k hk y _ same
    by_cases kb : k = b
    · subst k
      exact diff ((same i ib).trans (same j jb).symm)
    exact rest k kb hk

theorem liftPay (hz : IntegerMap z) (hm : 2 ≤ m) (nd : S.Nodup)
    (xc : ∀ i ∈ S, x i ≠ c) (place : ∀ i ∈ S, o (x i) = i)
    (out : b ∉ S) (full : ∀ i, i ≠ b → i ∈ S) (cost : total t S ≤ (a b:Int))
    (pair : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ (∀ v, ¬ f i v) ∧ (∀ v, ¬ f j v)) :
    Can z m a h c o R (pack c S (liftRow z m h c x t f)) := by
  apply liftPayOf hz hm nd xc out full cost
  obtain ⟨i,hi,j,hj,ij,fi,fj⟩ := pair
  refine ⟨i,hi,j,hj,?_⟩
  intro u left right
  have eq := (left.resolve_right (fi u)).symm.trans (right.resolve_right (fj u))
  exact ij ((place i hi).symm.trans ((congrArg o eq).trans (place j hj)))

end Layer.Pure
