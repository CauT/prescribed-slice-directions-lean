import LayerSpec
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat}

theorem chooseOwner {slots : List (Fin d)} (hd : 3 ≤ d) (c : Fin n)
    (len : slots.length = n-1) :
    ∃ (labels : List (Fin n)) (owner : Fin n → Fin d),
      (c::labels).Nodup ∧ (∀ x, x ∈ c::labels) ∧ labels.map owner = slots := by
  obtain ⟨xs,nd,all,hx⟩ := ordinaryList c
  suffices place : ∀ (ys : List (Fin n)) (s : List (Fin d)), ys.Nodup → s.length = ys.length →
      ∃ o : Fin n → Fin d, ys.map o = s by
    obtain ⟨o,ho⟩ := place xs slots (List.nodup_cons.mp nd).2 (by omega)
    exact ⟨xs,o,nd,all,ho⟩
  intro ys
  induction ys with
  | nil => intro s _ le; exact ⟨fun _ => ⟨0,by omega⟩,(List.eq_nil_of_length_eq_zero le).symm⟩
  | cons x ys ih =>
    intro s nd le
    cases s with
    | nil => simp at le
    | cons a s =>
      obtain ⟨fresh,tl⟩ := List.nodup_cons.mp nd
      obtain ⟨o,ho⟩ := ih s tl (by simpa using le)
      let p := fun y => if y = x then a else o y
      have eq : ys.map p = ys.map o := List.map_congr_left
        (by intro y hy; exact if_neg (fun (e : y = x) => fresh (e ▸ hy)))
      exact ⟨p,by rw [List.map_cons,eq,ho]; simp [p]⟩

end Layer
