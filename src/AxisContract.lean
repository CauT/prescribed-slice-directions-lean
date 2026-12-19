import ProfileCore

/-! Summing over an unused axis needs no additional slices. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]

noncomputable def omitWord (j : A) (w : {i // i ≠ j} → X) (a : X) (i : A) :=
  if h : i = j then a else w ⟨i,h⟩

noncomputable def omitSum (j : A) (L : List X) (T : Tensor A X K) (w : {i // i ≠ j} → X) :=
  total (fun a => T (omitWord j w a)) L

theorem Realizes.omitSum {j : A} {slots : List A} {T : Tensor A X K}
    (r : Realizes slots T) (miss : j ∉ slots) (L : List X) :
    Uses slots.length (Layer.omitSum j L T) := by
  have pull (c : K) (f : X → K) : total (fun a => c * f a) L = c * total f L := by
    induction L with
    | nil => rw [total,total,mulZ]
    | cons a l ih => rw [total,total,ih,dist]
  obtain ⟨ps,rfl,rep⟩ := r
  rw [List.length_map,funext rep]
  clear rep
  unfold Layer.omitSum
  induction ps with
  | nil => simp only [total,total_zero]; exact .nil
  | cons p ps ih =>
    have ne : p.axis ≠ j := fun e => miss (by simp [e])
    let i : {i // i ≠ j} := ⟨p.axis,ne⟩
    have away : Away i (Layer.omitSum j L p.rest) := by
      intro w v eq
      apply congrArg (fun f => total f L)
      funext a
      apply p.away
      intro k h
      unfold omitWord
      split
      · rfl
      · exact eq _ (fun e => h (congrArg Subtype.val e))
    simp only [total,Piece.value,omitWord,dif_neg ne,total_add,pull]
    exact .cons i p.first _ away (ih (fun e => miss (List.mem_cons_of_mem _ e)))

end Layer
