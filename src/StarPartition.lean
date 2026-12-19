import StarBase

/-! When every label is missing from some free list, equality of the
total sizes forces the missing sets to partition the labels. -/
namespace Star
open Diagonal Bands
open scoped Classical
variable {A X K : Type}

private theorem partitionAdd (l : List X) (f g : X → Nat) :
    total (fun x => f x + g x) l = total f l + total g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [total, ih, total, total]
    omega

private theorem partitionSwap (l : List X) (al : List A) (f : X → A → Nat) :
    total (fun x => total (f x) al) l =
      total (fun i => total (fun x => f x i) l) al := by
  induction al with
  | nil =>
    simp only [total]
    induction l with
    | nil => rfl
    | cons a l ih => rw [total, ih, Nat.zero_add]
  | cons i al ih =>
    simp only [total]
    rw [partitionAdd, ih]

private theorem partitionOnes (l : List X) :
    total (fun _ => (1 : Nat)) l = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [total, ih, List.length_cons, Nat.add_comm]

private theorem partitionIndicator (l : List X) (nd : l.Nodup) (t : X) :
    total (fun x => if t = x then (1 : Nat) else 0) l = if t ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [total, ih tail]
    by_cases e : t = x
    · subst x
      simp [fresh]
    · simp [e]

private theorem partitionMissing (l xs : List X) (nl : l.Nodup) (nx : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ l) :
    total (fun t => if t ∈ xs then (0 : Nat) else 1) l + xs.length = l.length := by
  have paired := partitionSwap l xs (fun t x => if t = x then 1 else 0)
  have reverse (x : X) : total (fun t => if t = x then (1 : Nat) else 0) l =
      if x ∈ l then 1 else 0 := by
    simpa only [eq_comm (a:=x)] using partitionIndicator l nl x
  simp only [partitionIndicator xs nx, reverse] at paired
  have hits : total (fun x => if x ∈ l then (1 : Nat) else 0) xs = xs.length := by
    clear paired nx
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [total, if_pos (sub x (List.mem_cons_self ..)),
          ih (fun y hy => sub y (List.mem_cons_of_mem _ hy)), List.length_cons, Nat.add_comm]
  rw [← hits, ← paired, ← partitionAdd]
  have one (t : X) : (if t ∈ xs then (0 : Nat) else 1) +
      (if t ∈ xs then 1 else 0) = 1 := by split <;> rfl
  simp only [one, partitionOnes]

private theorem partitionSize (bs : List (Piece A X K)) (al : List A)
    (nd : al.Nodup) (all : ∀ i, i ∈ al) :
    total (fun i => (factors bs i).length) al = bs.length := by
  have num (i : A) : (factors bs i).length =
      total (fun b => if b.axis = i then (1 : Nat) else 0) bs := by
    unfold factors
    rw [List.length_map, ← List.countP_eq_length_filter]
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.countP_cons, ih, total, Nat.add_comm]
      simp
  simp only [num]
  rw [← partitionSwap bs al (fun b i => if b.axis = i then 1 else 0)]
  simp only [partitionIndicator al nd, all, if_true, partitionOnes]

private theorem partitionAt (l : List X) (f : X → Nat) (t : X) (ht : t ∈ l) :
    f t ≤ total f l := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil t ht)
  | cons x l ih =>
    rw [total]
    rcases List.mem_cons.mp ht with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

private theorem sumBounds {Y : Type} (xs : List Y) (f g : Y → Nat)
    (point : ∀ y ∈ xs, f y ≤ g y) :
    total f xs ≤ total g xs ∧ (total g xs ≤ total f xs → ∀ y ∈ xs, f y = g y) := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,fun _ _ h => False.elim (List.not_mem_nil _ h)⟩
  | cons a xs ih =>
    obtain ⟨lt,eq⟩ := ih (fun y hy => point y (List.mem_cons_of_mem _ hy))
    have h := point a (List.mem_cons_self ..)
    rw [total,total]
    refine ⟨by omega,?_⟩
    intro le y hy
    rcases List.mem_cons.mp hy with rfl|mem
    · omega
    · exact eq (by omega) y mem

private theorem partitionTwo (al : List A) (f : A → Nat) (i j : A)
    (hi : i ∈ al) (hj : j ∈ al) (ne : j ≠ i) :
    f i + f j ≤ total f al := by
  induction al with
  | nil => exact False.elim (List.not_mem_nil _ hi)
  | cons a al ih =>
    rw [total]
    rcases List.mem_cons.mp hi with rfl | mi
    · exact Nat.add_le_add_left (partitionAt al f j ((List.mem_cons.mp hj).resolve_left ne)) _
    rcases List.mem_cons.mp hj with rfl | mj
    · have u := partitionAt al f i mi
      omega
    · exact Nat.le_trans (ih mi mj) (Nat.le_add_left _ _)

variable [Add K] [Mul K] [OfNat K 0] [OfNat K 1]

theorem exclusive {E : K → Prop} {bs : List (Piece A X K)} {l : List X} {c : X}
    (al : List A) (nd : al.Nodup) (all : ∀ i, i ∈ al) (nl : l.Nodup)
    (size : bs.length ≤ l.length) (fr : ∀ i, Frame E l c (factors bs i))
    (cover : ∀ t, t ∈ l → ∃ i, t ∉ (fr i).free) :
    l.length ≤ bs.length ∧
    (∀ i, l.length = (fr i).free.length + (factors bs i).length) ∧
    ∀ t, t ∈ l → ∀ i, t ∉ (fr i).free → ∀ j, j ≠ i → t ∈ (fr j).free := by
  let miss (t : X) (i : A) : Nat := if t ∈ (fr i).free then 0 else 1
  let cols := fun i => total (fun t => miss t i) l
  let rows := fun t => total (miss t) al
  have balance : total rows l = total cols al := partitionSwap l al miss
  have holes (i : A) : cols i + (fr i).free.length = l.length :=
    partitionMissing l (fr i).free nl (fr i).nd (fr i).sub
  have positive (t : X) (ht : t ∈ l) : 1 ≤ rows t := by
    obtain ⟨i, hi⟩ := cover t ht
    have le := partitionAt al (miss t) i (all i)
    simpa only [miss, if_neg hi] using le
  obtain ⟨lo,unique⟩ := sumBounds l (fun _ => 1) rows positive
  obtain ⟨hi,tight⟩ := sumBounds al cols (fun i => (factors bs i).length)
    (fun i _ => by
      change cols i ≤ (factors bs i).length
      have := holes i
      have := (fr i).count
      omega)
  rw [partitionOnes l] at lo unique
  rw [partitionSize bs al nd all] at hi tight
  refine ⟨by omega, ?_, ?_⟩
  · intro i
    have := holes i
    have := tight (by omega) i (all i)
    omega
  intro t ht i hi' j ne
  apply Classical.byContradiction
  intro hj
  have sum : total (miss t) al = 1 := (unique (by omega) t ht).symm
  have le := partitionTwo al (miss t) i j (all i) (all j) ne
  rw [sum] at le
  simp [miss, hi', hj] at le

theorem twoOthers {A : Type} (a d e : A) (ad : a ≠ d) (ae : a ≠ e) (de : d ≠ e)
    (i j : A) : ∃ k, k ≠ i ∧ k ≠ j := by
  by_cases ai : a = i
  · subst i
    by_cases dj : d = j
    · subst j
      exact ⟨e, Ne.symm ae, Ne.symm de⟩
    · exact ⟨d, Ne.symm ad, dj⟩
  by_cases aj : a = j
  · subst j
    by_cases di : d = i
    · subst i
      exact ⟨e, Ne.symm de, Ne.symm ae⟩
    · exact ⟨d, di, Ne.symm ad⟩
  exact ⟨a, ai, aj⟩

end Star
