import GraphBoundary
/-! The setwise denominator constraint depends only on cardinality in this
specialization. The cheapest forest consists of a single spanning star. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A : Type} {b : Budget A} {h : Nat} {S T : List A}

variable {d n N : Nat} {B : Nat → Nat} {U : List (Fin d)}

theorem countBudget_eq (b : Nat → Nat) (nd : U.Nodup) (P : Fin d → Prop)
    (iff : ∀ i, P i ↔ i ∈ U) : countBudget d b P = b U.length := by
  let l := (indices d).filter (fun i => decide (P i))
  have mem (i) : i ∈ l ↔ i ∈ U := by simp [l,indices_mem,iff]
  have nl : l.Nodup := List.Pairwise.filter _ (indices_nd d)
  have eq := Nat.le_antisymm (Strip.count nl (fun i => (mem i).mp))
    (Strip.count nd (fun i => (mem i).mpr))
  exact congrArg b eq

theorem countBudget_mem (b : Nat → Nat) (nd : U.Nodup) :
    countBudget d b (· ∈ U) = b U.length := countBudget_eq b nd _ (fun _ => Iff.rfl)

theorem countBudget_single (b : Nat → Nat) (i : Fin d) :
    countBudget d b (· = i) = b 1 := by
  have e : (· = i) = (· ∈ [i]) := funext fun _ => propext List.mem_singleton.symm
  rw [e,countBudget_mem b (by simp)]
  rfl

theorem countBudget_one (b : Nat → Nat) (i : Fin d) :
    one (countBudget d b) i = b (d-1) := by
  have nd := indices_nd d
  have e : (· ≠ i) = (· ∈ (indices d).erase i) := by
    funext x
    exact propext (by rw [nd.mem_erase_iff]; simp [indices_mem])
  rw [one,e,countBudget_mem b (nd.erase _),List.length_erase_of_mem (indices_mem _),indices_len]

theorem countBudget_two (b : Nat → Nat) {i j : Fin d} (ij : i ≠ j) :
    two (countBudget d b) i j = b (d-2) := by
  have nd := indices_nd d
  have jn : j ∈ (indices d).erase i := nd.mem_erase_iff.mpr ⟨ij.symm,indices_mem _⟩
  have e : (fun k => k ≠ i ∧ k ≠ j) = (· ∈ ((indices d).erase i).erase j) := by
    funext x
    exact propext (by rw [(nd.erase _).mem_erase_iff,nd.mem_erase_iff]; simp [indices_mem,and_comm])
  rw [two,e,countBudget_mem b ((nd.erase _).erase _),
    List.length_erase_of_mem jn,List.length_erase_of_mem (indices_mem _),indices_len]
  exact congrArg b (by omega)

theorem countBudget_delta (b : Nat → Nat) (h : Nat) :
    delta (countBudget d b) h = fun _ => h - b (d-1) := by
  funext i
  rw [delta,countBudget_one]

theorem uniformNeighbours (b : Nat → Nat) (h : Nat)
    (nd : U.Nodup) (many : 2 ≤ U.length) :
    (∃ t : Fin d → Nat, total t U ≤ countBudget d b (· ∈ U) ∧
      ∀ i ∈ U, delta (countBudget d b) h i ≤ t i ∧
        ∃ j ∈ U, i ≠ j ∧ h ≤ t i + t j + two (countBudget d b) i j) ↔
    let u := h - b (d-1)
    u * U.length + (h-b (d-2)-u-u) ≤ b U.length := by
  rw [countBudget_mem b nd,countBudget_delta]
  let u := h - b (d-1)
  let q := b (d-2)
  constructor
  · rintro ⟨t,cap,cov⟩
    obtain ⟨i,hi,_,_,_⟩ := graphSlotsPair nd many
    obtain ⟨j,hj,ij,pair⟩ := (cov i hi).2
    rw [countBudget_two b ij] at pair
    let R := (U.erase i).erase j
    have low : total (fun _ => u) R ≤ total t R :=
      graphMonoTotal (fun k hk => (cov k (List.mem_of_mem_erase (List.mem_of_mem_erase hk))).1)
    have base := graphPeelTotal (fun _ => u) nd hi hj ij
    rw [graphConstTotal u U] at base
    rw [graphPeelTotal t nd hi hj ij] at cap
    change u*U.length = u + (u + total (fun _ => u) R) at base
    change t i + (t j + total t R) ≤ b U.length at cap
    change u * U.length + (h-b (d-2)-u-u) ≤ b U.length
    have l : u ≤ t i := (cov i hi).1
    have r : u ≤ t j := (cov j hj).1
    omega
  · intro cap
    let w := h-q-u-u
    cases U with
    | nil => simp at many
    | cons x L =>
      have nx := (List.nodup_cons.mp nd).1
      let t := fun i => if i = x then u+w else u
      have tx : t x = u+w := if_pos rfl
      have ti (i) (hi : i ∈ L) : t i = u := if_neg (fun (e : i = x) => nx (e ▸ hi))
      obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil L (by rintro rfl; simp at many)
      have yx : y ≠ x := fun e => nx (e ▸ hy)
      refine ⟨t,?_,?_⟩
      · change u*(x::L).length+w ≤ b (x::L).length at cap
        rw [total,tx,graphEqTotal t (fun _ => u) ti,graphConstTotal]
        rw [List.length_cons,Nat.mul_succ] at cap
        rw [List.length_cons]
        omega
      · intro i hi
        rcases List.mem_cons.mp hi with rfl|mem
        · refine ⟨by rw [tx]; exact Nat.le_add_right ..,y,List.mem_cons_of_mem _ hy,yx.symm,?_⟩
          rw [tx,ti _ hy,countBudget_two b yx.symm]
          omega
        · have ix : i ≠ x := fun e => nx (e ▸ mem)
          refine ⟨Nat.le_of_eq (ti i mem).symm,x,List.mem_cons_self ..,ix,?_⟩
          rw [ti i mem,tx,countBudget_two b ix]
          omega

end Layer
