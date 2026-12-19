import LayerSpec

/-! A weighted contraction removes the first slice while leaving one
slice in each remaining slot, including repeated uses of the same axis. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]

noncomputable def rowEval (i : A) (l : List X) (v : X → K) (T : Tensor A X K) (w : A → X) : K :=
  total (fun t => v t * T (put w i t)) l

omit [Sub K] [OfNat K 1] [Laws K] in
theorem rowEval_away (i : A) (l : List X) (v : X → K) (T : Tensor A X K) :
    Away i (rowEval i l v T) := by
  intro w y eq
  have fixed (t : X) : put w i t = put y i t := by
    funext j
    by_cases ji : j = i
    · simp only [put,ji,if_true]
    simp only [put,if_neg ji,eq j ji]
  simp only [rowEval,fixed]

theorem dropHead {i : A} {f : X → K} {g : Tensor A X K} {L : List A} {T : Tensor A X K}
    (l : List X) (u v : X → K) (row : ∀ x, f x = u x * total (fun t => v t * f t) l)
    (ag : Away i g) (rest : Realizes L T) :
    let W : Tensor A X K := fun w => f (w i) * g w + T w
    Realizes L (fun w => W w - u (w i) * rowEval i l v W w) := by
  let P := fun (U : Tensor A X K) (w : A → X) => U w - u (w i) * rowEval i l v U w
  have add (U V : Tensor A X K) : P (fun w => U w + V w) = fun w => P U w + P V w := by
    funext w
    simp only [P,rowEval,dist,total_add,cross]
  have pull (l : List X) (c : K) (a : X → K) :
      total (fun t => v t * (c * a t)) l = c * total (fun t => v t * a t) l := by
    induction l with
    | nil => rw [total,total,mulZ]
    | cons x l ih => rw [total,total,ih,dist,swap]
  have same (a : X → K) (b : Tensor A X K) (ab : Away i b) :
      P (fun w => a (w i) * b w) =
        fun w => (a (w i) - u (w i) * total (fun t => v t * a t) l) * b w := by
    funext w
    have fix (t : X) : b (put w i t) = b w := ab _ _ (fun _ ne => if_neg ne)
    have atI (t : X) : put w i t i = t := if_pos rfl
    simp only [P,rowEval,fix,atI,mulC _ (b w),pull,distS]
    rw [swap]
  suffices h : Realizes L (P T) by
    change Realizes L (P (fun w => f (w i) * g w + T w))
    rw [add (fun w => f (w i) * g w) T,same f g ag]
    have zero (x : X) : f x - u x * total (fun t => v t * f t) l = 0 := by rw [← row,subS]
    simpa only [zero,mulC (0:K),mulZ,addC (0:K),addZ] using h
  obtain ⟨ps,rfl,rep⟩ := rest
  rw [funext rep]
  clear rep
  induction ps with
  | nil =>
    refine ⟨[],rfl,?_⟩
    intro w
    simp only [total,P,rowEval,mulZ,total_zero,subS]
  | cons p ps ih =>
    obtain ⟨qs,slots,sum⟩ := ih
    suffices ex : ∃ q : Piece A X K, q.axis = p.axis ∧ q.value = P p.value by
      obtain ⟨q,axis,eq⟩ := ex
      refine ⟨q::qs,by rw [List.map_cons,List.map_cons,axis,slots],?_⟩
      intro w
      simp only [total,add,eq,sum w]
    obtain ⟨j,a,b,ab⟩ := p
    by_cases ji : j = i
    · subst j
      exact ⟨⟨i,fun x => a x - u x * total (fun t => v t * a t) l,b,ab⟩,rfl,(same a b ab).symm⟩
    have away : Away j (P b) := by
      intro w y eq
      have fix (t : X) : b (put w i t) = b (put y i t) := by
        apply ab
        intro k kj
        simp only [put,eq k kj]
      simp only [P,rowEval,fix,ab w y eq,eq i (Ne.symm ji)]
    refine ⟨⟨j,a,P b,away⟩,rfl,?_⟩
    funext w
    have atJ (t : X) : put w i t j = w j := if_neg ji
    simp only [Piece.value,P,rowEval,atJ,pull,distS]
    rw [swap (u _) (a _)]

end Layer
