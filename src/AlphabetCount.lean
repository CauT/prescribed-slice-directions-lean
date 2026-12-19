import AlphabetSpec
import LayerPick

/-! Counting the exceptional coordinates of a surjective word. -/
namespace Layer
open Strip
variable {d n : Nat}

private theorem alphabetCover {S : List (Fin d)} {y : Fin d → Fin n} {t : Fin n}
    (ord : ∀ i, i ∈ S ↔ y i ≠ t) (all : ∀ x, ∃ i, y i = x) :
    ∀ x, x ∈ t :: S.map y := by
  intro x
  by_cases xt : x = t
  · exact List.mem_cons.mpr (.inl xt)
  obtain ⟨i,hi⟩ := all x
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,(ord i).mpr (hi ▸ xt),hi⟩)

/-- The n-1 chosen coordinates must carry all labels except the common one. -/
theorem alphabetLabels {slots : List (Fin d)} {y : Fin d → Fin n} {t : Fin n}
    (len : slots.length = n-1) (ord : ∀ i, i ∈ slots ↔ y i ≠ t)
    (all : ∀ x, ∃ i, y i = x) :
    (t :: slots.map y).Nodup ∧ ∀ x, x ∈ t :: slots.map y := by
  have cover := alphabetCover ord all
  have lt := t.isLt
  exact ⟨axisFullNodup (indices_nd n)
    (by rw [indices_len,List.length_cons,List.length_map,len]; omega)
    (fun x _ => cover x),cover⟩

/-- Every available slot is used by a different exceptional coordinate. -/
theorem alphabetSlots {slots S : List (Fin d)} {y : Fin d → Fin n} {t : Fin n}
    (len : slots.length = n-1) (nd : S.Nodup) (sub : ∀ i ∈ S, i ∈ slots)
    (ord : ∀ i, i ∈ S ↔ y i ≠ t) (all : ∀ x, ∃ i, y i = x) :
    slots.Nodup ∧ S.Perm slots := by
  have lo := Strip.count (indices_nd n) (fun x _ => alphabetCover ord all x)
  rw [indices_len,List.length_cons,List.length_map] at lo
  have size : S.length = slots.length := Nat.le_antisymm (Strip.count nd sub) (by omega)
  have ns := axisFullNodup nd size sub
  have rev := listFull S slots nd (Nat.le_of_eq size.symm) sub
  exact ⟨ns,Tabulate.permExt _ _ nd ns (fun i => ⟨sub i,rev i⟩)⟩

/-- If there are more letters than positions, no word can use the full alphabet. -/
theorem alphabetTooFew {h : Nat} {W : (Fin d → Fin n) → Prop} {b : (Fin d → Fin n) → Nat}
    {slots : List (Fin d)} (lt : d < n) : ¬ AlphabetFit W b h slots := by
  rintro ⟨_,y,_,all,_⟩
  have lo := Strip.count (ys:=(indices d).map y) (indices_nd n) (by
    intro t _
    obtain ⟨i,eq⟩ := all t
    exact List.mem_map.mpr ⟨i,indices_mem i,eq⟩)
  rw [List.length_map,indices_len,indices_len] at lo
  omega

end Layer
