import RingPrimitive
import RingProjection
import RingResidue

/-! Integralize a prescribed rational decomposition one slot at a time. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {L : List A}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K}

omit [Laws K] in
private theorem rowEval_int (hz : IntegerMap z) (i : A) (l : List X) (v : X → Int)
    (H : Tensor A X Int) (w : A → X) :
    z (rowEval i l v H w) = rowEval i l (fun x => z (v x)) (fun y => z (H y)) w := by
  unfold rowEval
  induction l with
  | nil => exact hz.zero
  | cons x l ih => rw [total,total,hz.add,hz.mul,ih]

/-- An integral array with rational slices has integral slices in the very
same slots. This includes zero slices and repeated directions. -/
theorem integralSlots (hz : IntegerMap z) (rat : RationalScalars z)
    (l : List X) (nd : l.Nodup) (all : ∀ x, x ∈ l) (H : Tensor A X Int) :
    Realizes L (fun w => z (H w)) ↔ Realizes L H := by
  refine ⟨?_,realize_map z hz.zero hz.add hz.mul⟩
  induction L generalizing H with
  | nil =>
    rintro ⟨bs,slots,eq⟩
    have : bs = [] := List.map_eq_nil.mp slots
    subst bs
    refine ⟨[],rfl,fun w => hz.inj _ _ ?_⟩
    exact (eq w).trans hz.zero.symm
  | cons j L ih =>
    rintro ⟨bs,slots,eq⟩
    cases bs with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨i,f,g,ag⟩ := b
      obtain ⟨rfl,rfl⟩ := List.cons.inj slots
      obtain ⟨p,q,row⟩ := primitiveRow hz rat l nd all f
      let U := fun w => total (fun b : Piece A X K => b.value w) bs
      have split : (fun w => f (w i) * g w + U w) = fun w => z (H w) :=
        funext fun w => (eq w).symm
      have tail := dropHead l (fun x => z (p x)) (fun x => z (q x)) row ag
        (show Realizes (bs.map Piece.axis) U from ⟨bs,rfl,fun _ => rfl⟩)
      let W : Tensor A X Int := fun w => H w - p (w i) * rowEval i l q H w
      have rec : Realizes (bs.map Piece.axis) (fun w => z (W w)) := by
        have val (w) := congrFun split w
        simpa only [W,hz.sub,hz.mul,rowEval_int hz,val] using tail
      obtain ⟨cs,slots,rep⟩ := ih W rec
      refine ⟨⟨i,p,rowEval i l q H,rowEval_away i l q H⟩::cs,by rw [List.map_cons,slots],?_⟩
      intro w
      rw [total,← rep w]
      change H w = p (w i) * rowEval i l q H w + (H w - p (w i) * rowEval i l q H w)
      omega

theorem Realizes.times {T : Tensor A X K} (rep : Realizes L T) (c : K) :
    Realizes L (fun w => c * T w) := by
  obtain ⟨bs,rfl,eq⟩ := rep
  let scale (b : Piece A X K) : Piece A X K :=
    ⟨b.axis,fun x => c * b.first x,b.rest,b.away⟩
  refine ⟨bs.map scale,List.map_map ..,?_⟩
  intro w
  dsimp only
  rw [eq]
  clear eq
  induction bs with
  | nil => exact mulZ _
  | cons b bs ih => rw [List.map_cons,total,total,dist,ih]; simp only [scale,Piece.value,mulA]

end Layer
