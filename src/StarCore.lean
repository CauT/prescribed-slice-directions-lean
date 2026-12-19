import StarExchange
import StarPartition

/-! Once the ordinary pivot sets partition the labels, a single
changed coordinate recovers the full divisibility of each pivot tail. -/
namespace Star
open Diagonal Diagonal.Laws Bands
open scoped Classical
variable {A X K : Type}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]

structure Core {E₀ : K → Prop} {bs : List (Piece A X K)} {l : List X} {c : X}
    (E : K → Prop) (q r : K) (fr : ∀ i, Frame E₀ l c (factors bs i)) : Prop where
  prev : Extends E₀ E
  count : ∀ i, l.length = (fr i).free.length + (factors bs i).length
  part : ∀ t, t ∈ l → ∀ i, t ∉ (fr i).free → ∀ j, j ≠ i → t ∈ (fr j).free
  small : ∀ i x, x ∈ (fr i).free → ∀ t, t ∈ l → t ∉ (fr i).free →
    Tiny E (q*r) ((fr i).row x t)

variable {E E₀ : K → Prop} {bs : List (Piece A X K)} {T : Tensor A X K}
variable {q r : K} {c : X} {l : List X} {al : List A}

theorem core (s : Sheet bs T l c al) (h : Control E q r c T)
    (size : bs.length ≤ l.length) (fr : ∀ i, Frame E l c (factors bs i))
    (cover : ∀ t ∈ l, ∃ i, t ∉ (fr i).free) : Core E q r fr := by
  obtain ⟨_,count,part⟩ := exclusive al s.nd s.all (List.nodup_cons.mp s.xn).2 size fr cover
  refine ⟨.refl _, count, part, ?_⟩
  -- Vary just the row at the unique missing axis of t.
  intro i x hx t ht miss
  let row (j : A) := if j = i then x else t
  have free (j : A) : row j ∈ (fr j).free := by
    by_cases eq : j = i
    · subst j
      simpa only [row, if_pos rfl] using hx
    · simpa only [row, if_neg eq] using part t ht i miss j eq
  have other (u : X) (diff : u ≠ t) : ∃ j, Tiny E (q*r) ((fr j).row (row j) u) := by
    have witness : ∃ j, j ≠ i ∧ u ∈ c :: (fr j).free := by
      rcases List.mem_cons.mp (s.xa u) with eq | hu
      · obtain ⟨j, ne, _⟩ := s.axes i i
        exact ⟨j, ne, List.mem_cons.mpr (.inl eq)⟩
      · obtain ⟨k, hk⟩ := cover u hu
        obtain ⟨j, ji, jk⟩ := s.axes i k
        exact ⟨j, ji, List.mem_cons_of_mem _ (part u hu k hk j jk)⟩
    obtain ⟨j, ne, mem⟩ := witness
    refine ⟨j, ?_⟩
    rw [(fr j).coeff _ (List.mem_cons_of_mem _ (free j)) _ mem,
      show row j = t from if_neg ne, if_neg diff]
    exact tinyZero h.e _
  have one (j : A) (ne : j ≠ i) : (fr j).row (row j) t = 1 := by
    have mem := List.mem_cons_of_mem c (part t ht i miss j ne)
    rw [show row j = t from if_neg ne, (fr j).coeff _ mem _ mem, if_pos rfl]
  have small := ordinary s h.toProfile fr (.refl _) row free t other
  rwa [prodSingle al s.nd s.all _ i one, show row i = x from if_pos rfl] at small

end Star
