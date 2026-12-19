import Std

/-! Row and diagonal constraints on a finite rectangular array. -/
namespace Strip

abbrev Slot (r n : Nat) := Fin r × Fin n

variable {r n : Nat}

def band (col : Bool) (p : Slot r n) : Nat :=
  if col then p.1.val + p.2.val else p.1.val

def Good (col : Bool) (x : Slot r n → Fin n) : Prop :=
  (∀ p, ∃ q : Slot r n, band col q = band col p ∧ q.2 = x p) ∧
  (∀ p q, band col p = band col q → x p = x q → p = q)

theorem baseGood (col : Bool) : Good (r:=r) (n:=n) col (fun p => p.2) := by
  refine ⟨fun p => ⟨p,rfl,rfl⟩,?_⟩
  intro p q eq same
  apply Prod.ext _ same
  apply Fin.ext
  cases col <;> simp only [band, Bool.false_eq_true, if_false, if_true, same] at eq
  · exact eq
  · exact Nat.add_right_cancel eq

/-- The order 2*row + label decreases both to the left in a row and
    toward earlier rows on a diagonal. A wrongly placed color would
    already occur on the relevant band. -/
theorem rigid {x : Slot r n → Fin n} (hr : Good false x) (hc : Good true x) :
    x = fun p => p.2 := by
  have step (k : Nat) : ∀ p : Slot r n, 2*p.1.val + p.2.val = k → x p = p.2 := by
    apply Nat.strongInductionOn k
    intro j ih p hp
    by_cases low : (x p).val < p.2.val
    · let q : Slot r n := (p.1,x p)
      have lt : 2*q.1.val + q.2.val < j := by dsimp [q]; omega
      have eq := hr.2 p q rfl (ih _ lt q rfl).symm
      exact (congrArg Prod.snd eq).symm
    by_cases high : (x p).val > p.2.val
    · obtain ⟨q,diag,color⟩ := hc.1 p
      have lt : 2*q.1.val + q.2.val < j := by
        change q.1.val + q.2.val = p.1.val + p.2.val at diag
        omega
      have eq := hc.2 q p diag ((ih _ lt q rfl).trans color)
      exact color.symm.trans (congrArg Prod.snd eq)
    exact Fin.ext (by omega)
  funext p
  exact step _ p rfl

def indices : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (indices n).map Fin.succ

def rectangle {X Y : Type} (ys : List Y) : List X → List (X × Y)
  | [] => []
  | x :: xs => ys.map (Prod.mk x) ++ rectangle ys xs

noncomputable def slots (r n : Nat) : List (Slot r n) :=
  rectangle (indices n) (indices r)

theorem indices_mem (i : Fin n) : i ∈ indices n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [indices]
    cases i using Fin.cases with
    | zero => exact List.mem_cons_self ..
    | succ j => exact List.mem_cons_of_mem 0 (List.mem_map.mpr ⟨j,ih j,rfl⟩)

theorem indices_nd (n : Nat) : (indices n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [indices,List.nodup_cons]
    constructor
    · intro mem
      obtain ⟨j,_,eq⟩ := List.mem_map.mp mem
      exact Fin.succ_ne_zero j eq
    · exact List.pairwise_map.mpr (List.Pairwise.imp
        (fun ne eq => ne (Fin.succ_inj.mp eq)) ih)

theorem indices_len (n : Nat) : (indices n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [indices,List.length_cons,List.length_map,ih]

variable {X Y : Type}

theorem rectangle_mem (ys : List Y) (xs : List X) (p : X × Y) :
    p ∈ rectangle ys xs ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  induction xs with
  | nil => simp [rectangle]
  | cons x xs ih =>
    rw [rectangle,List.mem_append,List.mem_map,ih,List.mem_cons]
    constructor
    · rintro (⟨y,hy,rfl⟩|⟨hx,hy⟩)
      · exact ⟨.inl rfl,hy⟩
      · exact ⟨.inr hx,hy⟩
    · rintro ⟨eq|mem,hy⟩
      · subst x
        exact .inl ⟨p.2,hy,rfl⟩
      · exact .inr ⟨mem,hy⟩

theorem rectangle_nd (ys : List Y) (xs : List X) (hy : ys.Nodup) (hx : xs.Nodup) :
    (rectangle ys xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp hx
    rw [rectangle]
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr ?_,ih nd,?_⟩
    · exact List.Pairwise.imp (fun ne eq => ne (Prod.mk.inj eq).2) hy
    · intro p hp q hq eq
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hp
      subst q
      exact fresh ((rectangle_mem _ _ _).mp hq).1

theorem rectangle_len (ys : List Y) (xs : List X) :
    (rectangle ys xs).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [rectangle]
  | cons x xs ih =>
    rw [rectangle,List.length_append,List.length_map,ih,List.length_cons,
        Nat.succ_mul,Nat.add_comm]

theorem slots_mem (p : Slot r n) : p ∈ slots r n :=
  (rectangle_mem _ _ _).mpr ⟨indices_mem _,indices_mem _⟩

theorem slots_nd (r n : Nat) : (slots r n).Nodup :=
  rectangle_nd _ _ (indices_nd n) (indices_nd r)

theorem slots_len (r n : Nat) : (slots r n).length = r*n := by
  rw [slots,rectangle_len,indices_len,indices_len]

theorem count [DecidableEq X] {xs ys : List X} (nd : xs.Nodup)
    (sub : ∀ p ∈ xs, p ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons p xs ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    have mem := sub p (List.mem_cons_self ..)
    have bound := ih (ys := ys.erase p) tail (by
      intro q hq
      have ne : q ≠ p := by rintro rfl; exact out hq
      exact (List.mem_erase_of_ne ne).mpr (sub q (List.mem_cons_of_mem _ hq)))
    rw [List.length_erase_of_mem mem] at bound
    have := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

/-- Each label has at most r+n possible bands of its selected kind. -/
theorem overflow {s : Nat} (f : Slot r n → Fin s) (c : Fin s → Bool)
    (h : s*(r+n) < r*n) :
    ∃ p q, p ≠ q ∧ f p = f q ∧ band (c (f p)) p = band (c (f p)) q := by
  have bound (p : Slot r n) : band (c (f p)) p < r+n := by
    unfold band
    split <;> omega
  let tag : Slot r n → Slot s (r+n) := fun p => (f p, ⟨band (c (f p)) p,bound p⟩)
  apply Classical.byContradiction
  intro no
  have separate {p q : Slot r n} (ne : p ≠ q) : tag p ≠ tag q := by
    intro eq
    have same : f p = f q := congrArg Prod.fst eq
    have sameBand : band (c (f p)) p = band (c (f q)) q :=
      congrArg (fun t : Slot s (r+n) => t.2.val) eq
    exact no ⟨p,q,ne,same,by rw [same]; rw [same] at sameBand; exact sameBand⟩
  have nd : ((slots r n).map tag).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp separate (slots_nd r n))
  have len := count (ys := slots s (r+n)) nd (fun p _ => slots_mem p)
  rw [List.length_map,slots_len,slots_len] at len
  exact Nat.not_le_of_lt h len

end Strip
