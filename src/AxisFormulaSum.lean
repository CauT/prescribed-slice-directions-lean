import GraphDirections

/-! The $k$ largest axis budgets are computed by sorting the axes, retaining
all ties. A prefix of length $k$ maximizes the total over sets of size $k$. -/
namespace Layer
open Bands Strip
variable {d n k h : Nat} {a : Fin d → Nat}
variable {S T : List (Fin d)}

private def insertAxis (a : Fin d → Nat) (i : Fin d) : List (Fin d) → List (Fin d)
  | [] => [i]
  | x :: xs => if a x ≤ a i then i :: x :: xs else x :: insertAxis a i xs

private theorem insertAxis_mem (a : Fin d → Nat) (i j : Fin d) (S : List (Fin d)) :
    j ∈ insertAxis a i S ↔ j = i ∨ j ∈ S := by
  induction S with
  | nil => simp [insertAxis]
  | cons x xs ih =>
    rw [insertAxis]
    split
    · exact List.mem_cons
    · simp only [List.mem_cons,ih,or_left_comm]

private theorem insertAxis_ok (a : Fin d → Nat) (i : Fin d)
    (nd : (i::S).Nodup) (desc : S.Pairwise (fun x y => a y ≤ a x)) :
    (insertAxis a i S).Nodup ∧ (insertAxis a i S).Pairwise (fun x y => a y ≤ a x) := by
  induction S with
  | nil => simp [insertAxis]
  | cons x xs ih =>
    obtain ⟨ix,nt⟩ := List.nodup_cons.mp nd
    obtain ⟨nx,nl⟩ := List.nodup_cons.mp nt
    obtain ⟨top,ord⟩ := List.pairwise_cons.mp desc
    rw [insertAxis]
    split
    · next le =>
      refine ⟨nd,List.pairwise_cons.mpr ⟨?_,desc⟩⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|mem
      · exact le
      exact Nat.le_trans (top _ mem) le
    · next gt =>
      obtain ⟨nn,ss⟩ := ih
        (List.nodup_cons.mpr ⟨fun hi => ix (List.mem_cons_of_mem _ hi),nl⟩) ord
      refine ⟨List.nodup_cons.mpr ⟨?_,nn⟩,List.pairwise_cons.mpr ⟨?_,ss⟩⟩
      · simp only [insertAxis_mem,nx,or_false]
        intro e
        exact ix (List.mem_cons.mpr (.inl e.symm))
      · intro y hy
        rcases (insertAxis_mem ..).mp hy with rfl|mem
        · exact Nat.le_of_lt (Nat.lt_of_not_ge gt)
        exact top _ mem

private def byBudget (a : Fin d → Nat) : List (Fin d) → List (Fin d)
  | [] => []
  | x::xs => insertAxis a x (byBudget a xs)

private theorem byBudget_ok (a : Fin d → Nat) (nd : S.Nodup) :
    (∀ i, i ∈ byBudget a S ↔ i ∈ S) ∧ (byBudget a S).Nodup ∧
    (byBudget a S).Pairwise (fun x y => a y ≤ a x) := by
  induction S with
  | nil => simp [byBudget]
  | cons x xs ih =>
    obtain ⟨nx,ns⟩ := List.nodup_cons.mp nd
    obtain ⟨mem,nn,desc⟩ := ih ns
    rw [byBudget]
    exact ⟨fun i => by rw [insertAxis_mem,mem,List.mem_cons],
      insertAxis_ok a x (List.nodup_cons.mpr ⟨fun h => nx ((mem _).mp h),nn⟩) desc⟩

/-- The axis order is nonincreasing in the budget, with ties kept distinct. -/
def axisOrder (a : Fin d → Nat) : List (Fin d) := byBudget a (indices d)

theorem axisOrder_spec (a : Fin d → Nat) :
    (∀ i, i ∈ axisOrder a) ∧ (axisOrder a).Nodup ∧ (axisOrder a).length = d ∧
    (axisOrder a).Pairwise (fun x y => a y ≤ a x) := by
  obtain ⟨mem,nd,desc⟩ := byBudget_ok a (indices_nd d)
  have every (i) : i ∈ axisOrder a := (mem i).mpr (indices_mem _)
  have lo := Strip.count (ys:=axisOrder a) (indices_nd d) (fun i _ => every i)
  rw [indices_len] at lo
  exact ⟨every,nd,Nat.le_antisymm (graphLength nd) lo,desc⟩

private theorem total_prefix (a : Fin d → Nat) (ord : T.Pairwise (fun x y => a y ≤ a x))
    (nd : S.Nodup) (sub : ∀ i ∈ S, i ∈ T) :
    total a S ≤ total a (T.take S.length) := by
  induction T generalizing S with
  | nil =>
    have small := Strip.count nd sub
    have e : S = [] := List.length_eq_zero.mp (Nat.eq_zero_of_le_zero small)
    simp [e]
  | cons x xs ih =>
    obtain ⟨top,desc⟩ := List.pairwise_cons.mp ord
    by_cases hx : x ∈ S
    · have rest := ih desc (nd.erase x) (fun i hi =>
        (List.mem_cons.mp (sub _ (List.mem_of_mem_erase hi))).resolve_left
          (nd.mem_erase_iff.mp hi).1)
      have len : S.length = (S.erase x).length+1 := by
        rw [List.length_erase_of_mem hx]; have := List.length_pos_of_mem hx; omega
      rw [graphRemove a nd hx,len,List.take_succ_cons,total]
      exact Nat.add_le_add (Nat.le_refl _) rest
    cases S with
    | nil => simp
    | cons y ys =>
      have into (i) (hi : i ∈ y::ys) : i ∈ xs :=
        (List.mem_cons.mp (sub i hi)).resolve_left (fun e => hx (e ▸ hi))
      exact Nat.add_le_add (top _ (into y (List.mem_cons_self ..)))
        (ih desc (List.nodup_cons.mp nd).2 (fun i hi => into i (List.mem_cons_of_mem _ hi)))

/-- Sum of the first k budgets after sorting. -/
def axisTopSum (a : Fin d → Nat) (k : Nat) := total a ((axisOrder a).take k)

theorem axisTopSum_max (a : Fin d → Nat) (nd : S.Nodup) :
    total a S ≤ axisTopSum a S.length := by
  obtain ⟨mem,_,_,ord⟩ := axisOrder_spec a
  exact total_prefix a ord nd (fun i _ => mem i)

theorem axisTopSum_attained (a : Fin d → Nat) (le : k ≤ d) :
    ∃ S : List (Fin d), S.Nodup ∧ S.length = k ∧ total a S = axisTopSum a k := by
  obtain ⟨_,nd,len,_⟩ := axisOrder_spec a
  exact ⟨(axisOrder a).take k,(List.take_sublist ..).nodup nd,
    by rw [List.length_take,len,Nat.min_eq_left le],rfl⟩

theorem axisTopSum_all (a : Fin d → Nat) :
    axisTopSum a d = total a (indices d) := by
  obtain ⟨mem,nd,len,_⟩ := axisOrder_spec a
  rw [axisTopSum,List.take_of_length_le (Nat.le_of_eq len)]
  exact graphPermTotal a nd (indices_nd _) (fun i => ⟨fun _ => indices_mem i,fun _ => mem i⟩)

end Layer
