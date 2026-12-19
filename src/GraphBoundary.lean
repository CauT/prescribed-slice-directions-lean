import GraphForest
/-! Feasibility when the directions may be chosen. The saturated case
on d-1 axes can be replaced by the complement of any usable pair. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A : Type} {b : Budget A} {h : Nat} {S T : List A}


theorem graphPeelTotal [BEq A] [LawfulBEq A] (t : A → Nat) (nd : S.Nodup) {x y : A} (hx : x ∈ S)
    (hy : y ∈ S) (ne : x ≠ y) :
    total t S = t x + (t y + total t ((S.erase x).erase y)) := by
  rw [graphRemove t nd hx,graphRemove t (nd.erase x) (nd.mem_erase_iff.mpr ⟨Ne.symm ne,hy⟩)]

theorem graphSlotsLong (ys : List A) {i j : A} (mi : i ∈ ys) (mj : j ∈ ys)
    (diff : i ≠ j) : 2 ≤ ys.length := by
  have nd : [i,j].Nodup := by simp [diff]
  have le := Strip.count (ys:=ys) nd (by
    intro k hk
    rcases List.mem_cons.mp hk with rfl|r
    · exact mi
    exact (List.mem_singleton.mp r).symm ▸ mj)
  simpa using le

theorem graphSlotsPair (nd : S.Nodup) (len : 2 ≤ S.length) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j := by
  cases S with
  | nil => simp at len
  | cons x S =>
    obtain ⟨nx,_⟩ := List.nodup_cons.mp nd
    have ne : S ≠ [] := by rintro rfl; simp at len
    obtain ⟨j,mj⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨x,by simp,j,List.mem_cons_of_mem _ mj,fun e => nx (e.symm ▸ mj)⟩

variable {d n N : Nat} {B : Budget (Fin d)} {U : List (Fin d)}

theorem graphLength (nd : U.Nodup) : U.length ≤ d := by
  have le := Strip.count nd (fun i _ => indices_mem i)
  rwa [indices_len] at le

theorem properLength (nd : U.Nodup) : (∃ z, z ∉ U) ↔ U.length < d := by
  constructor
  · rintro ⟨z,mz⟩
    have le := graphLength (List.nodup_cons.mpr ⟨mz,nd⟩)
    rw [List.length_cons] at le
    omega
  · intro lt
    apply Classical.byContradiction
    intro full
    have le := Strip.count (ys:=U) (indices_nd d) (fun i _ =>
      Classical.byContradiction (fun mi => full ⟨i,mi⟩))
    rw [indices_len] at le
    omega

private theorem singleFree (B : Budget (Fin d)) (hd : 3 ≤ d) (hN : 2 ≤ N) (z : Fin d)
    (ok : delta B h z ≤ B (· = z)) :
    ∃ R : List (Fin d), R.Nodup ∧ R ≠ [] ∧ R.length < d ∧
      R.length < N ∧ total (delta B h) R ≤ B (· ∈ R) := by
  refine ⟨[z],by simp,by simp,by simp; omega,by simp; omega,?_⟩
  simpa only [total,Nat.add_zero,List.mem_singleton] using ok

theorem replaceBoundary (hd : 3 ≤ d) (nd : U.Nodup) (len : U.length = d-1)
    (z : Fin d) (mz : z ∉ U) (t : Fin d → Nat) (cap : total t U ≤ B (· ∈ U))
    (cov : ∀ i ∈ U, delta B h i ≤ t i ∧
      ∃ j ∈ U, i ≠ j ∧ h ≤ t i + t j + two B i j) :
    ∃ R : List (Fin d), R.Nodup ∧ R ≠ [] ∧ R.length < d ∧
      R.length < U.length ∧ total (delta B h) R ≤ B (· ∈ R) := by
  by_cases small : h ≤ one B z
  · exact singleFree B hd (by omega) z (by unfold delta; omega)
  have mem (x) : x ∈ U ↔ x ≠ z := by
    refine ⟨fun hx e => mz (e ▸ hx),?_⟩
    intro ne
    apply Classical.byContradiction
    intro miss
    have nx : x ∉ z :: U := by simp [ne,miss]
    have too := graphLength (List.nodup_cons.mpr ⟨nx,List.nodup_cons.mpr ⟨mz,nd⟩⟩)
    simp only [List.length_cons] at too
    omega
  have az : B (· ∈ U) = one B z := congrArg B (funext fun x => propext (mem x))
  obtain ⟨i,hi,_,_,_⟩ := graphSlotsPair nd (by omega)
  obtain ⟨j,hj,ij,edge⟩ := (cov i hi).2
  have ji : j ∈ U.erase i := nd.mem_erase_iff.mpr ⟨ij.symm,hj⟩
  let R := (U.erase i).erase j
  have r (x) : x ∈ R ↔ x ≠ j ∧ x ≠ i ∧ x ∈ U := by
    dsimp [R]; rw [(nd.erase i).mem_erase_iff, nd.mem_erase_iff]
  have eq (x) : x ∈ z :: R ↔ x ≠ i ∧ x ≠ j := by
    by_cases xz : x = z
    · subst x; simp [((mem i).mp hi).symm,((mem j).mp hj).symm]
    simp only [List.mem_cons,r,mem,xz,false_or,ne_eq,not_false_eq_true,and_true,true_and,and_comm]
  have le := graphMonoTotal (S:=R) (p:=delta B h) (q:=t)
    (fun k hk => (cov k ((r k).mp hk).2.2).1)
  have lr : (z::R).length = d-2 := by
    dsimp [R]
    rw [List.length_erase_of_mem ji,List.length_erase_of_mem hi]
    omega
  refine ⟨z::R,List.nodup_cons.mpr ⟨fun hz => mz ((r z).mp hz).2.2,(nd.erase i).erase j⟩,
    by simp,by omega,by omega,?_⟩
  rw [az,graphPeelTotal t nd hi hj ij] at cap
  have cost : B (· ∈ z::R) = two B i j := congrArg B (funext fun x => propext (eq x))
  rw [total,cost,delta]
  change t i + (t j + total t R) ≤ one B z at cap
  omega


/-- With at least two ordinary labels, every relevant set with a spare label
can be equipped with a spare direction. Saturation below d-1 needs none. -/
def FreeChoice (B : Budget (Fin d)) (h N : Nat) : Prop :=
  ∃ U : List (Fin d), U.Nodup ∧ U ≠ [] ∧ U.length < d ∧
    (U.length = N → U.length ≤ d-2) ∧ Fits B h N U

theorem unrestricted (hd : 3 ≤ d) (hN : 2 ≤ N) :
    (∃ slots : List (Fin d), slots.length = N ∧ Pattern B h slots) ↔ FreeChoice B h N := by
  constructor
  · rintro ⟨slots,len,pattern⟩
    rcases pattern with ⟨i,_,_,cap⟩|⟨_,U,nd,ne,⟨z,mz⟩,_,fit⟩
    · obtain ⟨R,nr,rne,lt,lenr,capr⟩ :=
        singleFree B hd hN i (Nat.le_trans (Nat.sub_le _ _) cap)
      exact ⟨R,nr,rne,lt,by omega,.inl ⟨lenr,capr⟩⟩
    rw [len] at fit
    have lt := (properLength nd).mp ⟨z,mz⟩
    by_cases cut : U.length = N ∧ U.length = d-1
    · rcases fit with ⟨_,_⟩|⟨_,t,cap,cov⟩
      · omega
      obtain ⟨R,nr,rne,small,lenr,capr⟩ := replaceBoundary hd nd cut.2 z mz t cap cov
      exact ⟨R,nr,rne,small,by omega,.inl ⟨by omega,capr⟩⟩
    exact ⟨U,nd,ne,lt,by omega,fit⟩
  · rintro ⟨U,nd,ne,lt,_,fit⟩
    have le : U.length ≤ N := by rcases fit with ⟨_,_⟩|⟨_,_⟩ <;> omega
    obtain ⟨z,mz⟩ := (properLength nd).mpr lt
    let slots := U ++ List.replicate (N-U.length) z
    have len : slots.length = N := by
      simp only [slots,List.length_append,List.length_replicate]
      omega
    have sub (i) (hi : i ∈ U) : i ∈ slots := List.mem_append_left _ hi
    refine ⟨slots,len,.inr ⟨?_,U,nd,ne,⟨z,mz⟩,sub,by rwa [len]⟩⟩
    by_cases many : 2 ≤ U.length
    · obtain ⟨i,hi,j,hj,diff⟩ := graphSlotsPair nd many
      exact ⟨i,sub i hi,j,sub j hj,diff⟩
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ne
    have hz : z ∈ slots := List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega,rfl⟩)
    exact ⟨i,sub i hi,z,hz,fun e => mz (e ▸ hi)⟩

theorem oneLabel (B : Budget A) (h : Nat) :
    (∃ slots : List A, slots.length = 1 ∧ Pattern B h slots) ↔ ∃ i, h ≤ B (· = i) := by
  constructor
  · rintro ⟨slots,len,(⟨i,_,_,cap⟩|⟨⟨i,mi,j,mj,diff⟩,_⟩)⟩
    · exact ⟨i,cap⟩
    · have := graphSlotsLong slots mi mj diff
      omega
  · rintro ⟨i,cap⟩
    exact ⟨[i],rfl,.inl ⟨i,by simp,fun _ hj => List.mem_singleton.mp hj,cap⟩⟩

end Layer
