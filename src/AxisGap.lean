import AxisBoundaryTest
import ProfileTheorems

/-! Prescribed directions with integral multi-star entries, compared with
the same directions when every such entry has to vanish. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {K : Type} {d h s : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int}
variable {a : Fin d → Nat} {slots : List (Fin d)} {w l : Fin d}

private theorem axisTwoZero {i j : Fin d} (ij : i ≠ j) :
    two (axisBudget a) i j = 0 := by
  apply dif_neg
  rintro ⟨k,eq⟩
  have unik (u) (p : ¬ (u ≠ i ∧ u ≠ j)) : u = k :=
    Classical.byContradiction fun n => p ((Iff.of_eq (congrFun eq u)).mpr n)
  exact ij ((unik i (fun e => e.1 rfl)).trans (unik j (fun e => e.2 rfl)).symm)

/-- All active deficits are positive. A feasible subset therefore has
positive budget and must be the full set of active axes. -/
private theorem axisNeighbours (hd : 3 ≤ d) (nd : slots.Nodup)
    (len : slots.length = d-1) (out : w ∉ slots) (cap : axisMax a slots < h) :
    Pattern (axisBudget a) h slots ↔
    ∃ t : Fin d → Nat, total t slots ≤ a w ∧ ∀ i ∈ slots, h - a i ≤ t i ∧
      ∃ j ∈ slots, i ≠ j ∧ h ≤ t i + t j + two (axisBudget a) i j := by
  have full : (fun i => i ∈ slots) = (fun i => i ≠ w) := by
    funext i
    refine propext ⟨fun hi e => out (e ▸ hi),fun ne => ?_⟩
    have all := listFull (w::slots) (indices d) (List.nodup_cons.mpr ⟨out,nd⟩)
      (by rw [indices_len,List.length_cons]; omega) (fun k _ => indices_mem k) i (indices_mem i)
    exact (List.mem_cons.mp all).resolve_left ne
  have value : axisBudget a (· ≠ w) = a w := axisOne a w
  obtain ⟨x,hx,y,hy,xy⟩ := graphSlotsPair nd (by omega)
  unfold Pattern Fits
  rw [show delta (axisBudget a) h = (fun i => h - a i) by funext i; rw [delta,axisOne]]
  constructor
  · rintro (⟨i,_,only,_⟩|⟨_,S,ns,ne,_,sub,fit⟩)
    · exact False.elim (xy ((only x hx).trans (only y hy).symm))
    rcases fit with ⟨lt,pay⟩|⟨sz,t,cost,cov⟩
    · have zero : axisBudget a (· ∈ S) = 0 := by
        apply dif_neg
        rintro ⟨j,eq⟩
        have all := Strip.count (ys:=j::S) (indices_nd d) fun i _ =>
          List.mem_cons.mpr (Classical.or_iff_not_imp_left.mpr (Iff.of_eq (congrFun eq i)).mpr)
        rw [indices_len,List.length_cons] at all
        omega
      cases S with
      | nil => contradiction
      | cons i S =>
        have := axisMax_le.mp (Nat.le_refl (axisMax a slots)) i (sub i (List.mem_cons_self ..))
        rw [total] at pay
        omega
    have same (i) : i ∈ S ↔ i ∈ slots := ⟨sub i,listFull S slots ns (Nat.le_of_eq sz.symm) sub i⟩
    rw [graphPermTotal _ ns nd same,funext (fun i => propext (same i)),full,value] at cost
    simp only [same] at cov
    exact ⟨t,cost,cov⟩
  · rintro ⟨t,cost,cov⟩
    exact .inr ⟨⟨x,hx,y,hy,xy⟩,slots,nd,List.ne_nil_of_mem hx,⟨w,out⟩,fun _ => id,
      .inr ⟨rfl,t,by rwa [full,value],cov⟩⟩

private theorem axisDeltaSum (S : List (Fin d)) (cap : axisMax a S ≤ h) :
    total (fun i => h - a i) S + total a S = S.length*h := by
  induction S with
  | nil => simp [total]
  | cons i S ih =>
    change max (a i) (axisMax a S) ≤ h at cap
    rw [total,total,List.length_cons,Nat.succ_mul]
    omega

/-- A partner of any axis i forces at least (a i + a l - h) extra.
Charging the maximum such amount to a cheapest axis l suffices. -/
theorem axisIntegralDirections (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 3 ≤ d)
    (nd : slots.Nodup) (len : slots.length = d-1) (out : w ∉ slots)
    (hl : l ∈ slots) (least : ∀ i ∈ slots, a l ≤ a i) (cap : axisMax a slots < h) (c : Fin d) :
    (∃ Z G : Tensor (Fin d) (Fin d) K, Supported z m (axisBudget a) h c Z G ∧
       Realizes slots Z ∧ Minimum (d-1) Z) ↔
      (d-1)*h - total a slots + (a l + axisMax a slots - h) ≤ a w := by
  rw [directionClassification hz hm (by omega) hd (by omega) _ c len,
      axisNeighbours hd nd len out cap]
  let f := fun i => h - a i
  rw [← len,← axisDeltaSum slots (Nat.le_of_lt cap),Nat.add_sub_cancel]
  change _ ↔ total f slots + (a l + axisMax a slots - h) ≤ a w
  have high := axisMax_le.mp (Nat.le_refl (axisMax a slots))
  constructor
  · rintro ⟨t,cost,cov⟩
    have low : total f slots ≤ total t slots := graphMonoTotal fun i hi => (cov i hi).1
    have bound : axisMax a slots ≤ total t slots - total f slots + h - a l := by
      apply axisMax_le.mpr
      intro i hi
      obtain ⟨j,hj,ij,pair⟩ := (cov i hi).2
      rw [axisTwoZero ij] at pair
      have tail : total f ((slots.erase i).erase j) ≤ total t ((slots.erase i).erase j) :=
        graphMonoTotal fun k hk => (cov k (List.mem_of_mem_erase (List.mem_of_mem_erase hk))).1
      rw [graphPeelTotal t nd hi hj ij,graphPeelTotal f nd hi hj ij]
      have := high i hi
      have := high j hj
      have := least j hj
      dsimp only [f] at *
      omega
    have := high l hl
    omega
  · intro cost
    let e := a l + axisMax a slots - h
    let t := fun i => if i = l then f l + e else f i
    have tl : t l = f l + e := if_pos rfl
    have low (i) : h - a i ≤ t i := by dsimp only [t,f]; split <;> subst_vars <;> omega
    have link (i) (hi : i ∈ slots) : h ≤ t l + t i := by
      have := high i hi
      have := low i
      dsimp only [f,e] at tl
      omega
    refine ⟨t,?_,?_⟩
    · rw [graphRemove t nd hl,tl,
          graphEqTotal t f (fun i hi => if_neg (nd.mem_erase_iff.mp hi).1)]
      rw [graphRemove f nd hl] at cost
      omega
    intro i hi
    refine ⟨low i,?_⟩
    by_cases eq : i = l
    · subst i
      obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil (slots.erase l)
        (List.length_pos.mp (by rw [List.length_erase_of_mem hl]; omega))
      obtain ⟨jl,mem⟩ := nd.mem_erase_iff.mp hj
      exact ⟨j,mem,jl.symm,Nat.le_trans (link j mem) (Nat.le_add_right ..)⟩
    exact ⟨l,hl,eq,by have := link i hi; omega⟩

/-- If one active budget reaches h, its singleton has zero deficit. -/
theorem axisIntegralAll (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 3 ≤ d) (hh : 1 ≤ h)
    (nd : slots.Nodup) (len : slots.length = d-1) (out : w ∉ slots)
    (hl : l ∈ slots) (least : ∀ i ∈ slots, a l ≤ a i) (c : Fin d) :
    (∃ Z G : Tensor (Fin d) (Fin d) K, Supported z m (axisBudget a) h c Z G ∧
       Realizes slots Z ∧ Minimum (d-1) Z) ↔
      h ≤ axisMax a slots ∨ (d-1)*h - total a slots + (a l + axisMax a slots - h) ≤ a w := by
  by_cases cap : axisMax a slots < h
  · rw [or_iff_right (Nat.not_le_of_lt cap)]
    exact axisIntegralDirections hz hm hd nd len out hl least cap c
  obtain ⟨i,hi,peak⟩ := axisMax_mem a (List.ne_nil_of_mem hl)
  have enough : h ≤ a i := by omega
  rw [directionClassification hz hm hh hd (by omega) _ c len]
  refine iff_of_true (.inr ⟨graphSlotsPair nd (by omega),[i],by simp,by simp,
    ⟨w,by simp; exact fun e => out (e.symm ▸ hi)⟩,by simpa, .inl ⟨by simp; omega,?_⟩⟩)
    (.inl (Nat.not_lt.mp cap))
  simp [total,delta,axisOne,Nat.sub_eq_zero_of_le enough]

/-- The missing-axis budget starts at E with integral multi-star entries.
Requiring their vanishing raises it by min(h, least + greatest). -/
theorem axisLowGap (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 4 ≤ d)
    (nd : slots.Nodup) (len : slots.length = d-1) (out : w ∉ slots)
    (hl : l ∈ slots) (least : ∀ i ∈ slots, a l ≤ a i) (cap : axisMax a slots < h) (c : Fin d) :
    let E := (d-1)*h - total a slots + (a l + axisMax a slots - h)
    ((∃ Z G : Tensor (Fin d) (Fin d) K, AxisSupport z m a h c Z G ∧
       Realizes slots Z ∧ Minimum (d-1) Z) ↔ E + min h (a l + axisMax a slots) ≤ a w) ∧
    ((∃ Z G : Tensor (Fin d) (Fin d) K, Supported z m (axisBudget a) h c Z G ∧
       Realizes slots Z ∧ Minimum (d-1) Z) ↔ E ≤ a w) := by
  refine ⟨?_,axisIntegralDirections hz hm (by omega) nd len out hl least cap c⟩
  rw [axisLowDirections hz hm hd (by omega) nd len out hl least (Nat.le_of_lt cap) c]
  have := axisDeltaSum slots (Nat.le_of_lt cap)
  rw [len] at this
  omega

/-- For the same ordered list the two required budgets differ by s. -/
theorem axisGap (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 4 ≤ d)
    (hs : 1 ≤ s) (sh : 2*s ≤ h) (nd : slots.Nodup) (len : slots.length = d-1)
    (out : w ∉ slots) (zero : ∃ j ∈ slots, a j = 0) (peak : axisMax a slots = s)
    (sum : total a slots = 2*s) (c : Fin d) :
    ((∃ Z G : Tensor (Fin d) (Fin d) K, AxisSupport z m a h c Z G ∧
       Realizes slots Z ∧ Minimum (d-1) Z) ↔ (d-1)*h ≤ a w + s) ∧
    ((∃ Z G : Tensor (Fin d) (Fin d) K, Supported z m (axisBudget a) h c Z G ∧
       Realizes slots Z ∧ Minimum (d-1) Z) ↔ (d-1)*h ≤ a w + 2*s) := by
  obtain ⟨l,hl,eq⟩ := zero
  obtain ⟨pure,integral⟩ := axisLowGap hz hm hd nd len out hl
    (by intro i _; omega) (by omega : axisMax a slots < h) c
  rw [pure,integral,eq,peak,sum]
  have := Nat.mul_le_mul_right h (show 1 ≤ d-1 by omega)
  omega

noncomputable def axisPureCutoff (a : Fin d → Nat) (slots : List (Fin d)) (l : Fin d) (h : Nat) :=
  if AxisTestA d a h slots then 0 else (d-1)*h + a l + min h (axisMax a slots) - total a slots

def axisIntegralCutoff (a : Fin d → Nat) (slots : List (Fin d)) (l : Fin d) (h : Nat) :=
  if h ≤ axisMax a slots then 0 else (d-1)*h - total a slots + (a l + axisMax a slots - h)

/-- The budget on the omitted axis is the only free parameter.
Both thresholds are stated directly in terms of realization by tensors. -/
theorem axisCutoffs (hz : IntegerMap z) (hm : 2 ≤ m)
    (hd : 4 ≤ d) (hh : 1 ≤ h) (nd : slots.Nodup) (len : slots.length = d-1)
    (miss : w ∉ slots) (hl : l ∈ slots) (least : ∀ i ∈ slots, a l ≤ a i) (c : Fin d) :
    ((∃ Z G : Tensor (Fin d) (Fin d) K, AxisSupport z m a h c Z G ∧ Realizes slots Z ∧
      Minimum (d-1) Z) ↔ axisPureCutoff a slots l h ≤ a w) ∧
    ((∃ Z G : Tensor (Fin d) (Fin d) K, Supported z m (axisBudget a) h c Z G ∧ Realizes slots Z ∧
      Minimum (d-1) Z) ↔ axisIntegralCutoff a slots l h ≤ a w) := by
  rw [axisClassification hz hm hh (by omega) (by omega) a c len,
      axisEndpointTable hd hh nd len miss hl least,
      ← axisAllExceptOne a nd (by omega) w miss,
      axisIntegralAll hz hm (by omega) hh nd len miss hl least c]
  constructor
  · unfold axisPureCutoff
    by_cases yes : AxisTestA d a h slots
    · rw [if_pos yes]
      exact iff_of_true (.inl yes) (Nat.zero_le _)
    rw [if_neg yes,or_iff_right yes]
    omega
  · unfold axisIntegralCutoff
    split <;> omega

/-- On the boundary U = h, for a cheapest l the pure cutoff exceeds
the integral cutoff by 2h plus all active deficits except that of l. -/
theorem axisCapGap (hh : 1 ≤ h) (nd : slots.Nodup) (len : slots.length = d-1)
    (hl : l ∈ slots) (cap : axisMax a slots = h) :
    axisIntegralCutoff a slots l h = 0 ∧
    axisPureCutoff a slots l h = 2*h + total (fun i => h-a i) (slots.erase l) := by
  have upper := Nat.le_of_eq cap
  have price := axisDeltaSum slots upper
  rw [len,graphRemove (fun i => h-a i) nd hl] at price
  have small := axisMax_le.mp upper l hl
  unfold axisIntegralCutoff axisPureCutoff
  rw [if_pos (Nat.le_of_eq cap.symm),if_neg (axisTestAFails hh upper),cap]
  omega

private theorem axisOnePeak (nd : slots.Nodup) (hl : l ∈ slots) :
    axisMax a slots = h ∧ total a slots = h ↔
    ∃ u ∈ slots, a u = h ∧ ∀ i ∈ slots, i ≠ u → a i = 0 := by
  constructor
  · rintro ⟨mx,sm⟩
    obtain ⟨u,hu,eq⟩ := axisMax_mem a (List.ne_nil_of_mem hl)
    refine ⟨u,hu,eq.trans mx,?_⟩
    intro i hi ne
    have := leTotal a (nd.mem_erase_iff.mpr ⟨ne,hi⟩ : i ∈ slots.erase u)
    rw [graphRemove a nd hu] at sm
    omega
  rintro ⟨u,hu,eq,rest⟩
  have sm : total a slots = h := by
    rw [graphRemove a nd hu,eq,graphEqTotal a (fun _ => 0)
      (fun i hi => rest i (List.mem_of_mem_erase hi) (nd.mem_erase_iff.mp hi).1),
      graphConstTotal,Nat.zero_mul,Nat.add_zero]
  have lo := axisMax_le.mp (Nat.le_refl (axisMax a slots)) u hu
  exact ⟨Nat.le_antisymm (axisMax_le.mpr fun i hi => sm ▸ leTotal a hi) (eq ▸ lo),sm⟩

/-- At fixed order and precision, the largest possible difference is
attained exactly when a single active budget equals h and the rest vanish. -/
theorem axisMaxGap (hd : 4 ≤ d) (hh : 1 ≤ h) (nd : slots.Nodup) (len : slots.length = d-1)
    (hl : l ∈ slots) (least : ∀ i ∈ slots, a l ≤ a i) :
    axisIntegralCutoff a slots l h ≤ axisPureCutoff a slots l h ∧
    axisPureCutoff a slots l h - axisIntegralCutoff a slots l h ≤ (d-1)*h ∧
    (axisPureCutoff a slots l h - axisIntegralCutoff a slots l h = (d-1)*h ↔
      ∃ u ∈ slots, a u = h ∧ ∀ i ∈ slots, i ≠ u → a i = 0) := by
  rw [← axisOnePeak nd hl]
  have big : 3*h ≤ (d-1)*h := Nat.mul_le_mul_right h (by omega)
  obtain ⟨u,hu,top⟩ := axisMax_mem a (List.ne_nil_of_mem hl)
  have totalBound : axisMax a slots + 2*a l ≤ total a slots := by
    have b := graphMonoTotal (S:=slots.erase u) (p:=fun _ => a l) (q:=a)
      (fun i hi => least i (List.mem_of_mem_erase hi))
    rw [graphConstTotal] at b
    have := Nat.mul_le_mul_left (a l) (show 2 ≤ (slots.erase u).length by
      rw [List.length_erase_of_mem hu]; omega)
    rw [graphRemove a nd hu]
    omega
  unfold axisPureCutoff axisIntegralCutoff
  by_cases cap : axisMax a slots ≤ h
  · rw [if_neg (axisTestAFails hh cap)]
    have b := axisDeltaSum slots cap
    rw [len] at b
    split <;> omega
  rw [if_pos (by omega : h ≤ axisMax a slots)]
  split <;> omega

end Layer
