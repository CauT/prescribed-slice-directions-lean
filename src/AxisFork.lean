import AxisTransfer
/-! When the spare label shares an occupied axis, two products are needed.
Their projected tails at j agree, so subtracting leaves exactly the star
atom. Each of the two input products is already on admissible support. -/
namespace Layer.Pure
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat} {c : X}
variable {a : A → Nat} {o : X → A} {R : X → X → K}
variable {T U : Tensor A X K}

variable {S : List A} {x : A → X} {t : A → Int} {f : A → X → Prop}

variable {y : X} {i j : A}

private noncomputable def residual (z : Int → K) (m : Int) (h : Nat) (t : Int)
    (y u : X) := if u = y then powZ z m ((h:Int)-t) else 0

private theorem shiftRow (hz : IntegerMap z) (hm : 2 ≤ m)
    (xc : x j ≠ c) (yc : y ≠ c) (xy : x j ≠ y) (other : x i ≠ y)
    (fj : ∀ u, f j u ↔ u = x i ∨ u = y)
    (act : Inside z m a h c o R j (stem z m h c (x j) (powZ z m (t j)) (f j)))
    {x' : A → X} {f' : A → X → Prop} (xe : x' j = x j)
    (fe : ∀ u, f' j u ↔ u = x i) :
    Inside z m a h c o R j (fun u => liftRow z m h c x' t f' j u -
       ((if u = c then 1 else 0) + residual z m h (t j) y u)) := by
  have eq : (fun u => liftRow z m h c x' t f' j u -
       ((if u = c then 1 else 0) + residual z m h (t j) y u)) =
      (fun u => liftRow z m h c x t f j u - (if u = c then 1 else 0)) := by
    funext u
    by_cases uy : u = y
    · subst u
      simp only [liftRow,residual,stem,xe,if_neg xy.symm,if_neg yc,fe,if_neg other.symm,
        fj,or_true,if_true,mulZ,addC (0:K),addZ,subZ,distS,← powZ_nat hz hm,powZ_mul hz hm,
        show -(t j)+h = h-t j by omega]
    simp only [liftRow,residual,stem,xe,fe,fj,if_neg uy,uy,if_false,or_false,addZ]
  rw [eq]
  exact projectRow hz hm xc act

private theorem holdRow (hz : IntegerMap z)
    {x' : A → X} {t' : A → Int} {f' : A → X → Prop}
    (xe : x' j = y) (fe : ∀ v, ¬f' j v) (te : t' j = t j - h) :
    Inside z m a h c o R j (fun u =>
      liftRow z m h c x' t' f' j u - residual z m h (t j) y u) := by
  have eq : liftRow z m h c x' t' f' j = residual z m h (t j) y := by
    funext u
    by_cases uy : u = y
    · subst u
      simp only [liftRow,residual,stem,xe,te,if_true,mulO,
        show -(t j-h) = h-t j by omega]
    simp only [liftRow,residual,stem,xe,if_neg uy,if_neg (fe u),subS,ite_self,mulZ]
  simp only [eq,subS]
  exact .zero hz _

/-- The two input products have different choices of the repeated pivot.
Their difference has no terms supported on two or more stars in M. -/
theorem forkAtom (hz : IntegerMap z) (hm : 2 ≤ m)
    (nd : S.Nodup) (cost : PackedCost a h S t)
    (xc : ∀ i ∈ S, x i ≠ c) (yc : y ≠ c) (xy : ∀ i ∈ S, x i ≠ y)
    (si : i ∈ S) (sj : j ∈ S) (ne : i ≠ j)
    (miss : ¬f i y) (fj : ∀ u, f j u ↔ u = x i ∨ u = y)
    (act : Active z m a h c o R S x t f)
    (extra : Inside z m a h c o R i (stem z m h c y (powZ z m (t i)) (fun _ => False))) :
    Can z m a h c o R (atom c) := by
  let C := fun u : X => if u = c then (1:K) else 0
  let Y := residual z m h (t j) y
  let F := fun k u => if k = j then C u + Y u else C u
  let G := fun k u => if k = j then Y u else C u
  refine cancelPack nd sj F G (fun k kj u => by simp only [F,G,C,if_neg kj,and_self])
    (fun u => by simp only [F,G,C,if_true,addSub]) ?_ ?_
  · let x' := fun k => if k = i then y else x k
    let f' := fun k u => if k = i then False else if k = j then u = x i else f k u
    have safe (k) (hk : k ∈ S) : x' k ≠ c := by
      dsimp only [x']; split
      · exact yc
      · exact xc _ hk
    have sep : Separated S x' f' := by
      refine ⟨i,si,j,sj,?_⟩
      simp only [x',f',if_true,or_false,if_neg ne.symm]
      rintro u rfl (e|e)
      · exact xy j sj e.symm
      · exact xy i si e.symm
    apply movePack (x:=x') (f:=f') hz hm nd cost safe (fun _ => sep)
    intro k hk
    by_cases kj : k = j
    · subst k
      simp only [F,if_true]
      exact shiftRow (x:=x) (i:=i) (f:=f) hz hm (xc _ sj) yc (xy _ sj) (xy _ si)
        fj (act j sj) (if_neg ne.symm) (fun u => by simp [f',ne.symm])
    simp only [F,if_neg kj]
    apply projectRow hz hm (safe k hk)
    by_cases ki : k = i
    · subst k; simpa only [x',f',if_true] using extra
    simpa only [x',f',if_neg ki,if_neg kj] using act k hk
  · let x' := fun k => if k = j then y else x k
    let f' := fun k u => if k = j then False else f k u
    let t' := fun k => if k = j then t k - (h:Int) else t k
    have lower : PackedCost a h S t' := by
      apply cost.reduce
      intro k _
      dsimp only [t']
      split <;> omega
    have safe (k) (hk : k ∈ S) : x' k ≠ c := by
      dsimp only [x']; split
      · exact yc
      · exact xc _ hk
    have sep : Separated S x' f' := by
      refine ⟨i,si,j,sj,?_⟩
      simp only [x',f',if_true,or_false,if_neg ne]
      rintro u h₁ rfl
      exact h₁.elim (Ne.symm (xy i si)) miss
    apply movePack (x:=x') (f:=f') hz hm nd lower safe (fun _ => sep)
    intro k hk
    by_cases kj : k = j
    · subst k
      simp only [G,if_true]
      exact holdRow (t:=t) hz (if_pos rfl) (fun v => by simp [f']) (if_pos rfl)
    simp only [G,if_neg kj]
    apply projectRow hz hm (safe k hk)
    simpa only [x',f',t',if_neg kj] using act k hk

end Layer.Pure
