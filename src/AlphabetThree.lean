import AlphabetCount
import GraphBoundary

/-! Explicit forms of the all-label test in two extremal cases. -/
namespace Layer
open Strip
variable {d n h : Nat}

/-- With three labels, the exceptional axes must each carry a different
label, with the third label filling all remaining positions. -/
theorem alphabetThree {W : (Fin d → Fin 3) → Prop} {b : (Fin d → Fin 3) → Nat}
    {i j : Fin d} (hd : 3 ≤ d) :
    AlphabetFit W b h [i,j] ↔
      i ≠ j ∧ ∃ y t, W y ∧ 2*h ≤ b y ∧ y i ≠ y j ∧ y i ≠ t ∧ y j ≠ t ∧
        ∀ k, k ≠ i → k ≠ j → y k = t := by
  constructor
  · rintro ⟨nd,y,ok,all,⟨t,ord⟩,cap⟩
    have labels := (alphabetLabels rfl ord all).1
    have diff : y i ≠ y j := by
      intro eq
      exact (List.nodup_cons.mp (List.nodup_cons.mp labels).2).1
        (List.mem_singleton.mpr eq)
    refine ⟨by simpa using nd,y,t,ok,cap,diff,(ord _).mp (by simp),(ord _).mp (by simp),?_⟩
    intro k ki kj
    exact Classical.byContradiction (fun ne => (show k ∉ [i,j] by simp [ki,kj]) ((ord k).mpr ne))
  · rintro ⟨ij,y,t,ok,cap,diff,it,jt,rest⟩
    have nd : [i,j].Nodup := by simp [ij]
    obtain ⟨k,out⟩ := (properLength nd).mpr (by simpa using hd)
    have kt := rest k (fun eq => out (List.mem_cons.mpr (.inl eq)))
      (fun eq => out (List.mem_cons.mpr (.inr (List.mem_singleton.mpr eq))))
    refine ⟨nd,y,ok,?_,⟨t,?_⟩,cap⟩
    · have labels : [y i,y j,t].Nodup := by simp [diff,it,jt]
      have cover := listFull _ (indices 3) labels (by rw [indices_len]; exact Nat.le_refl _)
        (fun x _ => indices_mem x)
      intro x
      have mem := cover x (indices_mem x)
      simp at mem
      rcases mem with rfl|rfl|rfl
      · exact ⟨i,rfl⟩
      · exact ⟨j,rfl⟩
      · exact ⟨k,kt⟩
    · intro l
      by_cases li : l = i
      · simp [li,it]
      by_cases lj : l = j
      · simp [lj,jt]
      simp [li,lj,rest l li lj]

end Layer
