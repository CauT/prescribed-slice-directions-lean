import AxisSeeds
import AxisCornerRow
import BuildSeeds
/-! Recover the all-star atom without ever spending a multiple-star entry. -/
namespace Layer.Pure
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat} {c : X}
variable {a : A → Nat} {o : X → A} {R : X → X → K}
variable {T U : Tensor A X K}

variable {S : List A} {x : A → X} {t : A → Int} {f : A → X → Prop}

/-- Either the whole packed correction goes into G, or there is exactly
one star, with two different ordinary labels surviving every expansion. -/
def PackedCost (a : A → Nat) (h : Nat) (S : List A) (t : A → Int) : Prop :=
  total t S ≤ -(h:Int) ∨ (2 ≤ S.length ∧ ∃ w, w ∉ S ∧
    (∀ i, i ≠ w → i ∈ S) ∧ total t S ≤ (a w:Int))

theorem PackedCost.reduce {u : A → Int} (ok : PackedCost a h S t)
    (le : ∀ i ∈ S, u i ≤ t i) : PackedCost a h S u := by
  have mono : total u S ≤ total t S := by
    clear ok
    induction S with
    | nil => exact Int.le_refl _
    | cons i S ih =>
      exact Int.add_le_add (le i (by simp)) (ih fun j hj => le j (List.mem_cons_of_mem _ hj))
  rcases ok with low|⟨two,w,miss,all,cost⟩
  · exact .inl (Int.le_trans mono low)
  exact .inr ⟨two,w,miss,all,Int.le_trans mono cost⟩

/-- Only the product on the left of the telescope has to be paid.
The rows on the right can still be arbitrary. -/
theorem movePack (hz : IntegerMap z) (hm : 2 ≤ m) (nd : S.Nodup)
    (cost : PackedCost a h S t)
    (xc : ∀ i ∈ S, x i ≠ c) (sep : 2 ≤ S.length → Separated S x f)
    (V : A → X → K) (adj : ∀ i ∈ S, Inside z m a h c o R i
      (fun u => liftRow z m h c x t f i u - V i u)) :
    Can z m a h c o R (pack c S V) := by
  refine Can.peel ?_ (telescopePack hz nd adj)
  rcases cost with low|⟨two,w,out,full,budget⟩
  · apply SliceSpan.pay
    intro w
    rw [pack]
    split
    · apply payMulti hz
      obtain ⟨v,eq⟩ := liftProduct (h:=h) (c:=c) hz hm x t f w S
      obtain ⟨p,ep⟩ := powZ_mult hz hm (show (h:Int) ≤ -total t S by omega)
      exact ⟨p*v,by rw [eq,ep,← hz.mul,Int.mul_assoc]⟩
    exact payZero hz
  exact liftPayOf hz hm nd xc out full budget (sep two)

theorem projectRow (hz : IntegerMap z) (hm : 2 ≤ m) {i : A}
    (xc : x i ≠ c)
    (sl : Inside z m a h c o R i (stem z m h c (x i) (powZ z m (t i)) (f i))) :
    Inside z m a h c o R i
      (fun u => liftRow z m h c x t f i u - (if u = c then 1 else 0)) := by
  simp only [liftRow_eq hz hm xc]
  exact sl.scale _

theorem bareAtom (hz : IntegerMap z) (hm : 2 ≤ m) (nd : S.Nodup)
    (cost : PackedCost a h S t) (xc : ∀ i ∈ S, x i ≠ c)
    (place : ∀ i ∈ S, o (x i) = i)
    (act : Active z m a h c o R S x t (fun _ _ => False)) :
    Can z m a h c o R (atom c) := by
  rw [← starPack c nd]
  apply movePack hz hm nd cost xc _ _ (f:=fun _ _ => False)
  · intro i hi
    exact projectRow hz hm (xc i hi) (act i hi)
  intro two
  match S with
  | [] => simp at two
  | [_] => simp at two
  | i::j::L =>
    have hi : i ∈ i::j::L := by simp
    have hj : j ∈ i::j::L := by simp
    have ne : i ≠ j := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
    refine ⟨i,hi,j,hj,?_⟩
    simp only [or_false]
    intro u eq eq'
    exact separateOwner place hi hj ne (eq.symm.trans eq')

/-- Packs differing at one position subtract by subtracting that row. -/
theorem cancelPack (nd : S.Nodup) {j : A} (sj : j ∈ S) (F G : A → X → K)
    (star : ∀ i, i ≠ j → ∀ u, F i u = (if u = c then 1 else 0) ∧ G i u = F i u)
    (diff : ∀ u, F j u - G j u = (if u = c then 1 else 0))
    (first : Can z m a h c o R (pack c S F))
    (last : Can z m a h c o R (pack c S G)) :
    Can z m a h c o R (atom c) := by
  let C : A → X → K := fun _ u => if u = c then 1 else 0
  have eq : (fun w => pack c S F w - pack c S G w) = pack c S C := by
    funext w
    simp only [pack]
    split
    · obtain ⟨L,_,mem,e⟩ := isolate (K:=K) S nd j sj
      have sameF := prod_congr L (fun i => F i (w i)) (fun i => C i (w i))
        (fun i hi => (star i ((mem i).mp hi).2 _).1)
      have sameG := prod_congr L (fun i => G i (w i)) (fun i => F i (w i))
        (fun i hi => (star i ((mem i).mp hi).2 _).2)
      rw [e,e (fun i => G i (w i)),e (fun i => C i (w i)),sameG,sameF,
        mulC (F j _),mulC (G j _),← distS,diff,mulC]
    exact subS (0:K)
  have ok := first.sub last
  rw [eq] at ok
  simpa only [C,starPack (K:=K) c nd] using ok

end Layer.Pure
