import GraphCount
import check_profile

/-! The unrestricted threshold for a budget depending only on cardinality. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A : Type} {b : Budget A} {h : Nat} {S T : List A}

variable {d n : Nat} {B : Nat → Nat}

theorem fits_uniform {U : List (Fin d)} {N : Nat} (nd : U.Nodup) (hn : 2 ≤ N) :
    Fits (countBudget d B) h N U ↔
    let t := h - B (d-1)
    (U.length < N ∧ t*U.length ≤ B U.length) ∨
    (U.length = N ∧ t*U.length + (h-B (d-2)-t-t) ≤ B U.length) := by
  have free : total (delta (countBudget d B) h) U = (h-B (d-1))*U.length := by
    rw [countBudget_delta,graphConstTotal]
  unfold Fits
  rw [free]
  by_cases full : U.length = N
  · have many : 2 ≤ U.length := by omega
    rw [uniformNeighbours B h nd many,countBudget_mem B nd]
  · simp only [countBudget_mem B nd,full,false_and,or_false]

theorem count_iff {d n h : Nat} {b : Nat → Nat} (hd : 3 ≤ d) (hn : 2 ≤ n) :
    (∃ slots : List (Fin d), slots.length = n-1 ∧ Pattern (countBudget d b) h slots) ↔
      h ≤ _root_.Profile.threshold d n b := by
  rw [← _root_.Profile.threshold_iff hd hn]
  by_cases two : n = 2
  · subst n
    rw [show 2-1 = 1 by rfl,oneLabel]
    simp only [_root_.Profile.test,if_true,countBudget_single]
    exact ⟨fun ⟨_,ht⟩ => ht,fun ht => ⟨⟨0,by omega⟩,ht⟩⟩
  have many : 2 ≤ n-1 := by omega
  rw [unrestricted hd many]
  simp only [_root_.Profile.test,if_neg two]
  constructor
  · rintro ⟨U,nd,ne,lt,bound,fit⟩
    rw [fits_uniform nd many] at fit
    rcases fit with ⟨l,free⟩|⟨full,cost⟩
    · have pos : U.length ≠ 0 := fun e => ne (List.length_eq_zero.mp e)
      exact .inl ⟨U.length,by omega,l,lt,free⟩
    · exact .inr ⟨by have := bound full; omega, by rwa [full] at cost⟩
  · have take (j : Nat) (jh : j ≤ d) : ∃ U : List (Fin d), U.Nodup ∧ U.length = j :=
      ⟨(indices d).take j,(List.take_sublist ..).nodup (indices_nd d),
        by rw [List.length_take,indices_len,Nat.min_eq_left jh]⟩
    rintro (⟨j,pos,lt,small,cost⟩|⟨bound,cost⟩)
    · obtain ⟨U,nd,len⟩ := take j (by omega)
      refine ⟨U,nd,fun e => by simp [e] at len; omega, by omega,by omega,?_⟩
      rw [fits_uniform nd many,len]
      exact .inl ⟨lt,cost⟩
    · obtain ⟨U,nd,len⟩ := take (n-1) (by omega)
      refine ⟨U,nd,fun e => by simp [e] at len; omega, by omega,by omega,?_⟩
      rw [fits_uniform nd many,len]
      exact .inr ⟨rfl,cost⟩

end Layer
