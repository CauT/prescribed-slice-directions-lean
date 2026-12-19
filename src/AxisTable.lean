import AxisLower
import AxisFormula

/-! Eliminate the auxiliary lists and exponents of the constructions. The
tests below only refer to the number of labels, the active axes, their
budgets and the unique missing axis in the boundary case. -/
namespace Layer
open Bands Strip
variable {d n h : Nat} {a : Fin d → Nat} {slots S : List (Fin d)}

def AxisTestA (n : Nat) (a : Fin d → Nat) (h : Nat) (slots : List (Fin d)) : Prop :=
  ∃ S : List (Fin d), S.Nodup ∧ S ≠ [] ∧ (∀ i ∈ S, i ∈ slots) ∧
    S.length < n-1 ∧ S.length ≤ d-2 ∧ (S.length+1)*h ≤ total a S

theorem axisTestAFails (hh : 1 ≤ h) (cap : axisMax a slots ≤ h) :
    ¬ AxisTestA n a h slots := by
  rintro ⟨S,_,_,sub,_,_,good⟩
  have le := graphMonoTotal (p:=a) (q:=fun _ => h) (S:=S)
    (fun i hi => axisMax_le.mp cap i (sub i hi))
  rw [graphConstTotal,Nat.mul_comm] at le
  rw [Nat.succ_mul] at good
  omega

/-- For the prescribed directions, rows A, B and C1 or C2/C3 in the notes. -/
def AxisTable (n : Nat) (a : Fin d → Nat) (h : Nat) (slots : List (Fin d)) : Prop :=
  2 ≤ numAxes slots ∧
    (AxisTestA n a h slots ∨
     (d < n ∧ d-1 ≤ numAxes slots ∧ (d-1)*h ≤ total a (indices d)) ∨
     (n = d ∧ numAxes slots = d-1 ∧ ∃ w, w ∉ slots ∧
       ((d-1)*h ≤ a w ∨ (4 ≤ d ∧ ∃ j ∈ slots,
          (d-1)*h + min h (axisMax a (slots.erase j)) ≤ total a (indices d) - a j))))

private theorem axisCornerTotal (nd : slots.Nodup) (full : slots.length+1 = d)
    {w j : Fin d} (out : w ∉ slots) (perm : (j::S).Perm slots) (a : Fin d → Nat) :
    total a (indices d) - a j = total a S + a w := by
  obtain ⟨_,mem,uniq⟩ := axisPermFacts perm
  rw [← axisAllExceptOne a nd full w out,← graphPermTotal a (uniq nd) nd mem,total]
  omega

private theorem axisEraseBound (nd : slots.Nodup) {j : Fin d} (perm : (j::S).Perm slots)
    {u : Nat} (cap : ∀ i ∈ S, a i ≤ u) : axisMax a (slots.erase j) ≤ u := by
  apply axisMax_le.mpr
  intro i hi
  obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp hi
  exact cap i ((List.mem_cons.mp (((axisPermFacts perm).2.1 i).mpr mem)).resolve_left ne)

/-- Exact translation between the constructive parameters and the numerical table. -/
theorem axisTable_iff (hd : 3 ≤ d) (len : slots.length = n-1) :
    AxisPattern a h slots ↔ AxisTable n a h slots := by
  unfold AxisPattern AxisTable
  rw [axesPair]
  apply and_congr Iff.rfl
  constructor
  · rintro (⟨S,nd,ne,sub,lt,good⟩|⟨nd,full,w,out,good⟩)
    · rcases good with ⟨small,cap⟩|⟨full,w,out,cap⟩
      · exact .inl ⟨S,nd,ne,sub,by omega,by omega,cap⟩
      have size : S.length ≤ numAxes slots :=
        Strip.count nd (fun i hi => (active_mem _).mpr (sub i hi))
      rw [axisAllExceptOne a nd full w out,show S.length = d-1 by omega] at cap
      exact .inr (.inl ⟨by omega,by omega,cap⟩)
    have lo : slots.length ≤ numAxes slots := Strip.count nd (fun i => (active_mem i).mpr)
    have hi := axesCount_le slots
    have eq : slots.length = d-1 := (congrArg (· - 1) full)
    have same : n = d := by clear good; omega
    refine .inr (.inr ⟨same,(Nat.le_antisymm hi lo).trans eq,w,out,?_⟩)
    rw [← eq]
    rcases good with cap | ⟨four,j,hj,S,perm,u,_,lo,cost⟩
    · exact .inl cap
    refine .inr ⟨four,j,hj,?_⟩
    rw [axisCornerTotal nd full out perm a]
    rcases lo with rfl|cap
    · omega
    have := axisEraseBound nd perm cap
    omega
  rintro (⟨S,nd,ne,sub,lt,small,cap⟩|⟨big,size,cap⟩|⟨rfl,cnt,w,out,good⟩)
  · exact .inl ⟨S,nd,ne,sub,by omega,.inl ⟨by omega,cap⟩⟩
  · let S := (activeAxes slots).take (d-1)
    have nd : S.Nodup := (active_nodup slots).take
    have sl : S.length = d-1 := by
      exact (List.length_take _ _).trans (Nat.min_eq_left size)
    obtain ⟨w,out⟩ := (properLength nd).mpr (by omega)
    refine .inl ⟨S,nd,fun e => by rw [e] at sl; simp at sl; omega,
      fun i hi => (active_mem _).mp (List.mem_of_mem_take hi),by omega,
      .inr ⟨by omega,w,out,?_⟩⟩
    rw [axisAllExceptOne a nd (by omega) w out,sl]
    exact cap
  have nd := axisFullNodup (slots:=slots) (active_nodup slots) (cnt.trans len.symm)
    (fun i => (active_mem i).mp)
  have full : slots.length + 1 = n := by rw [len,Nat.sub_add_cancel (by omega)]
  refine .inr ⟨nd,full,w,out,?_⟩
  rw [len]
  rcases good with cap|⟨four,j,hj,cost⟩
  · exact .inl cap
  have perm := Tabulate.permErase j slots hj
  rw [axisCornerTotal nd full out perm a] at cost
  refine .inr ⟨four,j,hj,_,perm,min h (axisMax a (slots.erase j)),by omega,?_,cost⟩
  by_cases high : h ≤ axisMax a (slots.erase j)
  · exact .inl (Nat.min_eq_left high)
  exact .inr (axisMax_le.mp (by omega))

/-- Eliminate the choice of deleted axis, for arbitrary budgets. -/
theorem axisEndpoint (a : Fin d → Nat) (h : Nat) (nd : slots.Nodup) (many : 2 ≤ slots.length)
    {l : Fin d} (least : ∀ i ∈ slots, a l ≤ a i) {j : Fin d} (hj : j ∈ slots) :
    a l + min h (axisMax a slots) ≤ a j + min h (axisMax a (slots.erase j)) := by
  have len := List.length_erase_of_mem hj
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil (slots.erase j) (by rintro e; rw [e,List.length_nil] at len; omega)
  have hit (i) (hi : i ∈ slots.erase j) : a i ≤ axisMax a (slots.erase j) :=
    axisMax_le.mp (Nat.le_refl _) i hi
  have kl := least k (List.mem_of_mem_erase hk)
  have ku := hit k hk
  have jl := least j hj
  have hi : axisMax a slots ≤ max (a j) (axisMax a (slots.erase j)) := by
    apply axisMax_le.mpr
    intro i mem
    by_cases eq : i = j
    · rw [eq]; exact Nat.le_max_left ..
    exact Nat.le_trans (hit i (nd.mem_erase_iff.mpr ⟨eq,mem⟩)) (Nat.le_max_right ..)
  omega

/-- For n=d and d-1 distinct directions the entire test becomes A or
a boundary condition using only the total, least and greatest budgets. -/
theorem axisEndpointTable {w : Fin d} (hd : 4 ≤ d) (hh : 1 ≤ h)
    (nd : slots.Nodup) (len : slots.length = d-1) (out : w ∉ slots)
    {l : Fin d} (hl : l ∈ slots) (least : ∀ i ∈ slots, a l ≤ a i) :
    AxisTable d a h slots ↔
    AxisTestA d a h slots ∨
    (d-1)*h + a l + min h (axisMax a slots) ≤ total a (indices d) := by
  have pos : 1 ≤ (d-1)*h := Nat.mul_pos (by omega) hh
  have size : slots.length+1 = d := by omega
  have count : numAxes slots = d-1 :=
    (Nat.le_antisymm (axesCount_le slots) (Strip.count nd (fun i => (active_mem i).mpr))).trans len
  constructor
  · rintro ⟨_,good|⟨lt,_⟩|⟨_,_,v,miss,ok⟩⟩
    · exact .inl good
    · exact False.elim ((Nat.lt_irrefl _) lt)
    right
    rcases ok with pay|⟨_,j,hj,pay⟩
    · have all := axisAllExceptOne a nd size v miss
      have tot := graphRemove a nd hl
      have best := axisEndpoint a h nd (by omega) least hl
      have cap : axisMax a (slots.erase l) ≤ total a (slots.erase l) :=
        axisMax_le.mpr fun _ hi => leTotal a hi
      omega
    have best := axisEndpoint a h nd (by omega) least hj
    omega
  rintro (good|pay)
  · exact ⟨by omega,.inl good⟩
  have le : axisMax a (slots.erase l) ≤ axisMax a slots :=
    axisMax_le.mpr (fun i hi => axisMax_le.mp (Nat.le_refl _) i (List.mem_of_mem_erase hi))
  exact ⟨by omega,.inr (.inr ⟨rfl,count,w,out,.inr ⟨hd,l,hl,by omega⟩⟩)⟩

theorem axisLowTable (hd : 4 ≤ d) (hh : 1 ≤ h)
    (nd : slots.Nodup) (len : slots.length = d-1) {w : Fin d} (out : w ∉ slots)
    {l : Fin d} (hl : l ∈ slots) (least : ∀ i ∈ slots, a l ≤ a i)
    (cap : axisMax a slots ≤ h) :
    AxisTable d a h slots ↔ (d-1)*h + a l + axisMax a slots ≤ total a slots + a w := by
  rw [axisEndpointTable hd hh nd len out hl least,Nat.min_eq_right cap,
      axisAllExceptOne a nd (by omega) w out]
  exact or_iff_right (axisTestAFails hh cap)

end Layer
