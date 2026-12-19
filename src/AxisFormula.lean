import AxisSpec
import AxisFormulaSum
/-! Elimination of the direction list for the pure single-star model. The
last case in the prescribed test can lose one more axis when the directions
are free. The boundary at n=d≥4 admits one extra prefix length. -/
namespace Layer
open Bands Strip
variable {d n h k : Nat} {a : Fin d → Nat} {slots S : List (Fin d)}

/-- Largest prefix size contributing to the free-direction bound. -/
def axisLimit (d n : Nat) : Nat :=
  if n = d ∧ 4 ≤ d then d-1 else min (n-2) (d-2)

/-- Maximum of the integer floors A_s/(s+1) for 0 ≤ s ≤ k. -/
def axisPeak (a : Fin d → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => max (axisPeak a k) (axisTopSum a (k+1) / (k+2))

/-- With more labels than axes, the total budget has a second use. -/
def axisThreshold (n : Nat) (a : Fin d → Nat) : Nat :=
  let peak := axisPeak a (axisLimit d n)
  if d < n then max peak (axisTopSum a d / (d-1)) else peak

theorem axisPeak_iff :
    h ≤ axisPeak a k ↔ ∃ s, s ≤ k ∧ (s+1)*h ≤ axisTopSum a s := by
  induction k with
  | zero =>
    have z : axisTopSum a 0 = 0 := by simp [axisTopSum,total]
    simp [axisPeak,z]
  | succ k ih =>
    rw [axisPeak]
    have div := Nat.le_div_iff_mul_le (x:=h) (y:=axisTopSum a (k+1))
      (show 0 < k+2 by omega)
    rw [Nat.mul_comm] at div
    constructor
    · intro cap
      by_cases last : h ≤ axisTopSum a (k+1) / (k+2)
      · exact ⟨k+1,Nat.le_refl _,div.mp last⟩
      obtain ⟨s,le,ok⟩ := ih.mp (by omega)
      exact ⟨s,by omega,ok⟩
    · rintro ⟨s,le,cap⟩
      by_cases last : s = k+1
      · subst s
        have := div.mpr cap
        omega
      have := ih.mpr ⟨s,by omega,cap⟩
      omega

theorem axisThreshold_iff (hd : 3 ≤ d) (hh : 1 ≤ h) :
    h ≤ axisThreshold n a ↔
    (∃ S : List (Fin d), S.Nodup ∧ S ≠ [] ∧ S.length ≤ axisLimit d n ∧
       (S.length+1)*h ≤ total a S) ∨
    (d < n ∧ (d-1)*h ≤ total a (indices d)) := by
  have div := Nat.le_div_iff_mul_le (x:=h) (y:=total a (indices d)) (show 0 < d-1 by omega)
  rw [Nat.mul_comm] at div
  have sep : h ≤ axisThreshold n a ↔
      h ≤ axisPeak a (axisLimit d n) ∨ (d < n ∧ (d-1)*h ≤ total a (indices d)) := by
    simp only [axisThreshold,axisTopSum_all,← div]
    split <;> omega
  rw [sep,axisPeak_iff]
  apply or_congr _ Iff.rfl
  constructor
  · rintro ⟨s,le,cap⟩
    have bound : axisLimit d n ≤ d := by unfold axisLimit; split <;> omega
    obtain ⟨S,nd,len,attain⟩ := axisTopSum_attained a (Nat.le_trans le bound)
    have cost : (S.length+1)*h ≤ total a S := by rwa [len,attain]
    refine ⟨S,nd,?_,by omega,cost⟩
    rintro rfl
    simp [total] at cost
    omega
  · rintro ⟨S,nd,_,len,cap⟩
    exact ⟨S.length,len,Nat.le_trans cap (axisTopSum_max a nd)⟩

theorem axisAllExceptOne (a : Fin d → Nat) (nd : S.Nodup) (len : S.length+1 = d)
    (w : Fin d) (out : w ∉ S) : total a S + a w = total a (indices d) := by
  have more := List.nodup_cons.mpr ⟨out,nd⟩
  have all (i : Fin d) : i ∈ w::S := by
    apply Classical.byContradiction
    intro miss
    have too := graphLength (List.nodup_cons.mpr ⟨miss,more⟩)
    simp only [List.length_cons] at too
    omega
  rw [← graphPermTotal a more (indices_nd d)
    (fun i => ⟨fun _ => indices_mem _,fun _ => all i⟩),total,Nat.add_comm]

private theorem axisBudgetBound (hd : 3 ≤ d) (hn : 2 ≤ n) (hh : 1 ≤ h)
    (len : slots.length = n-1) (pat : AxisPattern a h slots) :
    h ≤ axisThreshold n a := by
  rw [axisThreshold_iff hd hh]
  rcases pat.2 with ⟨S,nd,ne,_,lt,good⟩ | ⟨nd,full,w,out,good⟩
  · rcases good with ⟨small,cap⟩|⟨full,w,out,cap⟩
    · exact .inl ⟨S,nd,ne,by unfold axisLimit; split <;> omega,cap⟩
    · rw [axisAllExceptOne a nd full w out,show S.length = d-1 by omega] at cap
      exact .inr ⟨by omega,cap⟩
  left
  rcases good with cap|⟨four,j,_,R,perm,u,_,lo,cost⟩
  · refine ⟨[w],by simp,by simp,?_,?_⟩
    · rw [List.length_singleton]; unfold axisLimit; split <;> omega
    · simp only [List.length_singleton,total,Nat.add_zero]
      exact Nat.le_trans (Nat.mul_le_mul_right h (by omega)) cap
  have bound : axisLimit d n = d-1 := if_pos ⟨by omega,four⟩
  obtain ⟨size,mem,uniq⟩ := axisPermFacts perm
  rw [List.length_cons] at size
  have nw : w ∉ R := fun hw => out ((mem w).mp (List.mem_cons_of_mem _ hw))
  have nr := (List.nodup_cons.mp (uniq nd)).2
  rcases lo with rfl|small
  · refine ⟨w::R,List.nodup_cons.mpr ⟨nw,nr⟩,by simp,by rw [List.length_cons]; omega,?_⟩
    rw [List.length_cons,size,Nat.succ_mul,total,Nat.add_comm (a w)]
    exact cost
  cases R with
  | nil => simp at size; omega
  | cons x xs =>
    have pay := small x (List.mem_cons_self ..)
    simp only [List.length_cons] at size
    rw [total] at cost
    refine ⟨w::xs,List.nodup_cons.mpr ⟨fun hx => nw (List.mem_cons_of_mem _ hx),
      (List.nodup_cons.mp nr).2⟩,by simp,by rw [List.length_cons]; omega,?_⟩
    rw [List.length_cons,size,total]
    omega

private theorem axisFill (nd : S.Nodup) (ne : S ≠ []) (lt : S.length < n-1)
    (good : (S.length+2 ≤ d ∧ (S.length+1)*h ≤ total a S) ∨
      (S.length+1 = d ∧ ∃ w, w ∉ S ∧ S.length*h ≤ total a S + a w)) :
    ∃ slots, slots.length = n-1 ∧ AxisPattern a h slots := by
  obtain ⟨w,out⟩ := (properLength nd).mpr (by rcases good with h | h <;> omega)
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ne
  let slots := S ++ List.replicate (n-1-S.length) w
  have len : slots.length = n-1 := by
    simp only [slots,List.length_append,List.length_replicate]
    exact Nat.add_sub_of_le (Nat.le_of_lt lt)
  have sub (j) (hj : j ∈ S) : j ∈ slots := List.mem_append_left _ hj
  have hw : w ∈ slots := List.mem_append_right _
    (List.mem_replicate.mpr ⟨Nat.ne_of_gt (Nat.sub_pos_of_lt lt),rfl⟩)
  exact ⟨slots,len,⟨i,sub i hi,w,hw,fun e => out (e ▸ hi)⟩,.inl ⟨S,nd,ne,sub,by rwa [len],good⟩⟩

private theorem axisUseBoundary (same : n = d) (four : 4 ≤ d)
    (nd : S.Nodup) (ne : S ≠ []) (size : S.length = d-1)
    (cost : (S.length+1)*h ≤ total a S) :
    ∃ slots, slots.length = n-1 ∧ AxisPattern a h slots := by
  obtain ⟨j,out⟩ := (properLength nd).mpr (by omega)
  cases S with
  | nil => contradiction
  | cons w R =>
    obtain ⟨nw,nr⟩ := List.nodup_cons.mp nd
    obtain ⟨jw,nj⟩ := not_or.mp (fun u => out (List.mem_cons.mpr u))
    have ns := List.nodup_cons.mpr ⟨nj,nr⟩
    rw [List.length_cons] at size
    rw [List.length_cons,Nat.succ_mul,total,Nat.add_comm (a w)] at cost
    refine ⟨j::R,by rw [List.length_cons,size,same],graphSlotsPair ns
      (by rw [List.length_cons,size]; omega),.inr ⟨ns,by rw [List.length_cons,size]; omega,
        w,?_,.inr ⟨four,j,List.mem_cons_self ..,R,Tabulate.permRefl _,
        h,Nat.le_refl _,.inl rfl,cost⟩⟩⟩
    exact fun hw => (List.mem_cons.mp hw).elim (Ne.symm jw) nw

/-- The complete unrestricted feasibility test for unequal single-star budgets. -/
theorem axisFree (hd : 3 ≤ d) (hn : 2 ≤ n) (hh : 1 ≤ h) :
    (∃ slots, slots.length = n-1 ∧ AxisPattern a h slots) ↔ h ≤ axisThreshold n a := by
  constructor
  · rintro ⟨slots,len,pat⟩
    exact axisBudgetBound hd hn hh len pat
  rw [axisThreshold_iff hd hh]
  rintro (⟨S,nd,ne,size,cap⟩|⟨many,cap⟩)
  · by_cases small : S.length ≤ min (n-2) (d-2)
    · exact axisFill nd ne (by omega) (.inl ⟨by omega,cap⟩)
    unfold axisLimit at size
    split at size
    · next edge =>
      exact axisUseBoundary edge.1 edge.2 nd ne (by omega) cap
    contradiction
  let w : Fin d := ⟨0,by omega⟩
  let S := (indices d).erase w
  have nd : S.Nodup := (indices_nd d).erase w
  have size : S.length = d-1 := by
    rw [show S = (indices d).erase w from rfl,List.length_erase_of_mem (indices_mem _),indices_len]
  have out : w ∉ S := (indices_nd d).not_mem_erase
  have cost : S.length*h ≤ total a S + a w := by
    rwa [axisAllExceptOne a nd (by omega) w out,size]
  exact axisFill nd (fun e => by simp [e] at size; omega) (by omega)
    (.inr ⟨by omega,w,out,cost⟩)

private theorem uniformPeak (u : Nat) (le : k ≤ d) :
    axisPeak (fun _ : Fin d => u) k = k*u/(k+1) := by
  have flat (s : Nat) (hs : s ≤ k) :
      axisTopSum (fun _ : Fin d => u) s = s*u := by
    obtain ⟨S,_,size,hit⟩ := axisTopSum_attained (fun _ : Fin d => u) (Nat.le_trans hs le)
    rw [← hit,graphConstTotal,size,Nat.mul_comm]
  have iff (h) : h ≤ axisPeak (fun _ : Fin d => u) k ↔ h ≤ k*u/(k+1) := by
    rw [axisPeak_iff]
    constructor
    · rintro ⟨s,hs,cap⟩
      rw [flat s hs,Nat.mul_comm (s+1)] at cap
      have small := (Nat.le_div_iff_mul_le (show 0 < s+1 by omega)).mpr cap
      rw [← Profile.deficit_iff] at small ⊢
      exact Nat.le_trans small (Nat.mul_le_mul_right _ hs)
    · intro cap
      refine ⟨k,Nat.le_refl _,?_⟩
      rw [flat k (Nat.le_refl k),Nat.mul_comm (k+1)]
      exact (Nat.le_div_iff_mul_le (by omega)).mp cap
  exact Nat.le_antisymm ((iff _).mp (Nat.le_refl _)) ((iff _).mpr (Nat.le_refl _))

/-- The equal-budget specialization recovers all branches of the original
single-star formula, including the exceptional n=d=3 boundary. -/
theorem axisThreshold_uniform (hd : 3 ≤ d) (hn : 2 ≤ n) (u : Nat) :
    axisThreshold n (fun _ : Fin d => u) = Profile.sigma d n u := by
  have le : axisLimit d n ≤ d := by unfold axisLimit; split <;> omega
  simp only [axisThreshold,Profile.sigma,uniformPeak u le]
  by_cases big : d < n
  · rw [if_pos big,if_pos big,axisTopSum_all,graphConstTotal,indices_len]
    have eq : u*d/(d-1) = u + u/(d-1) := by
      have e : u*d = u+u*(d-1) := by
        rw [Nat.add_comm,← Nat.mul_succ,show (d-1).succ = d by omega]
      rw [e,Nat.add_mul_div_right _ _ (by omega),Nat.add_comm]
    have bound : axisLimit d n*u / (axisLimit d n+1) ≤ u :=
      Nat.div_le_of_le_mul (Nat.mul_le_mul_right u (Nat.le_succ _))
    rw [eq]
    exact Nat.max_eq_right (Nat.le_trans bound (Nat.le_add_right ..))
  rw [if_neg big,if_neg big]
  unfold axisLimit
  split
  · rw [Nat.sub_add_cancel (by omega)]
  · rw [Nat.min_eq_left (by omega),show n-2+1 = n-1 by omega]

/-- At n=d the longest special prefix disappears on passage to d+1 labels.
The all-axis budget then dominates its contribution. -/
theorem axisThreshold_mono (hd : 3 ≤ d) (n : Nat) (a : Fin d → Nat) :
    axisThreshold n a ≤ axisThreshold (n+1) a := by
  by_cases pos : 1 ≤ axisThreshold n a
  · rw [axisThreshold_iff hd pos]
    rcases (axisThreshold_iff (a:=a) (n:=n) hd pos).mp (Nat.le_refl _) with
      ⟨S,nd,ne,bound,cost⟩|⟨big,cap⟩
    · by_cases fits : S.length ≤ axisLimit d (n+1)
      · exact .inl ⟨S,nd,ne,fits,cost⟩
      have edge : n = d ∧ S.length+1 = d := by
        unfold axisLimit at fits bound
        split at fits <;> split at bound <;> omega
      obtain ⟨w,out⟩ := (properLength nd).mpr (by omega)
      refine .inr ⟨by omega,?_⟩
      rw [← axisAllExceptOne a nd edge.2 w out]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (show d-1 ≤ S.length+1 by omega))
        (Nat.le_trans cost (Nat.le_add_right ..))
    · exact .inr ⟨by omega,cap⟩
  omega

theorem axisThreshold_stable (hn : d < n) (a : Fin d → Nat) :
    axisThreshold n a = axisThreshold (d+1) a := by
  simp only [axisThreshold,axisLimit,if_pos hn,if_pos (Nat.lt_succ_self d),
    if_neg (show ¬(n = d ∧ 4 ≤ d) by omega),if_neg (show ¬(d+1 = d ∧ 4 ≤ d) by omega),
    Nat.min_eq_right (show d-2 ≤ n-2 by omega),Nat.min_eq_right (show d-2 ≤ d+1-2 by omega)]

end Layer
