import Std

/-! Scalar part of the profile theorem, independent of any tensor or field library.
The graph and tensor reductions in the research note are separate arguments. -/
namespace Profile

/-- Exclusion for N = d-1. The complement of a pair has cost rest + (h-a). -/
theorem boundary {h a q u v rest : Nat} (ha : a ≤ h) (hf : q < rest + (h-a)) :
    a < u + v + rest + (h - q - u - v) := by omega

/-- Largest free-set increment allowed by sizes 1 to r. -/
def free (b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r+1 => max (free b r) (b (r+1) / (r+1))

theorem free_iff {b : Nat → Nat} {r t : Nat} (hr : 1 ≤ r) :
    t ≤ free b r ↔ ∃ j, 1 ≤ j ∧ j ≤ r ∧ t * j ≤ b j := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [free]
    have div := Nat.le_div_iff_mul_le (x := t) (y := b (r+1)) (show 0 < r+1 by omega)
    constructor
    · intro ht
      by_cases h : t ≤ b (r+1) / (r+1)
      · exact ⟨r+1, hr, Nat.le_refl _, div.mp h⟩
      have pos : 1 ≤ r := by
        apply Classical.byContradiction
        intro hz
        have he : r = 0 := by omega
        subst r
        simp [free] at ht h
        omega
      obtain ⟨j, p, rj, hj⟩ := (ih pos).mp (by omega)
      exact ⟨j, p, by omega, hj⟩
    · rintro ⟨j, p, rj, hj⟩
      by_cases he : j = r+1
      · subst j
        have := div.mpr hj
        omega
      have := (ih (by omega)).mpr ⟨j, p, by omega, hj⟩
      omega

/-- Truncating a negative numerator at zero has no effect after taking max. -/
def extra (k a c q : Nat) : Nat := min (c / k) ((c+q-a) / (k-1))

theorem extra_iff {k a c q h : Nat} (hk : 2 ≤ k) (ha : a < h) :
    h-a ≤ extra k a c q ↔ (h-a)*k + (h-q-(h-a)-(h-a)) ≤ c := by
  have t : 1 ≤ h-a := by omega
  have pos := Nat.mul_le_mul_left (h-a) (show 1 ≤ k-1 by omega)
  rw [Nat.mul_one] at pos
  have eq : (h-a)*k = (h-a)*(k-1) + (h-a) := by
    rw [← Nat.mul_succ, show (k-1).succ = k by omega]
  rw [extra, Nat.le_min, Nat.le_div_iff_mul_le (by omega), Nat.le_div_iff_mul_le (by omega)]
  omega

def threshold (d n : Nat) (b : Nat → Nat) : Nat :=
  if n = 2 then b 1 else
  let a := b (d-1)
  let k := n-1
  a + max (free b (min (k-1) (d-1)))
          (if k ≤ d-2 then extra k a (b k) (b (d-2)) else 0)

/-- Conditions (I) and (II) after identifying equal edge weights. -/
def test (d n : Nat) (b : Nat → Nat) (h : Nat) : Prop :=
  if n = 2 then h ≤ b 1 else
  let k := n-1
  let t := h - b (d-1)
  (∃ j, 1 ≤ j ∧ j < k ∧ j < d ∧ t*j ≤ b j) ∨
    (k ≤ d-2 ∧ t*k + (h-b (d-2)-t-t) ≤ b k)

theorem threshold_iff {d n h : Nat} {b : Nat → Nat} (hd : 3 ≤ d) (hn : 2 ≤ n) :
    test d n b h ↔ h ≤ threshold d n b := by
  by_cases two : n = 2
  · simp [test,threshold,two]
  simp only [test, threshold, if_neg two]
  have f : (∃ j, 1 ≤ j ∧ j < n-1 ∧ j < d ∧ (h-b (d-1))*j ≤ b j) ↔
      h-b (d-1) ≤ free b (min (n-1-1) (d-1)) := by
    rw [free_iff (by omega)]
    constructor
    · rintro ⟨j, p, k, r, hj⟩
      exact ⟨j, p, by omega, hj⟩
    · rintro ⟨j, p, k, hj⟩
      exact ⟨j, p, by omega, by omega, hj⟩
  rw [f]
  by_cases ha : b (d-1) < h
  · have e := extra_iff (k := n-1) (c := b (n-1)) (q := b (d-2)) (by omega) ha
    split <;> omega
  · omega

def jumps (d j : Nat) : Nat := if j = d-1 then 2*j*j else j*j

theorem prefix_jumps {d j : Nat} (hj : j < d-1) : free (jumps d) j = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [free, ih (by omega)]
    have hj' : jumps d (j+1) = (j+1)*(j+1) := if_neg (by omega)
    rw [hj', Nat.mul_div_cancel _ (by omega)]
    omega

theorem jump_values {d n : Nat} (hd : 3 ≤ d) (hn : 2 ≤ n) :
    threshold d n (jumps d) =
      if n = 2 then 1 else 2*(d-1)*(d-1) + (if n ≤ d then n-2 else 2*(d-1)) := by
  have top : jumps d (d-1) = 2*(d-1)*(d-1) := if_pos rfl
  unfold threshold
  by_cases hn2 : n = 2
  · simp [hn2, jumps, show 1 ≠ d-1 by omega]
  simp only [if_neg hn2, top]
  by_cases hnd : n ≤ d
  · rw [if_pos hnd, Nat.min_eq_left (by omega), prefix_jumps (by omega)]
    split
    · next h =>
      have p : jumps d (n-1) = (n-1)*(n-1) := if_neg (by omega)
      have q : jumps d (d-2) = (d-2)*(d-2) := if_neg (by omega)
      have pn := Nat.mul_le_mul (show n-1 ≤ d-1 by omega) (show n-1 ≤ d-1 by omega)
      have qn := Nat.mul_le_mul (show d-2 ≤ d-1 by omega) (show d-2 ≤ d-1 by omega)
      have zero : jumps d (n-1) + jumps d (d-2) - 2*(d-1)*(d-1) = 0 := by
        rw [p, q, Nat.mul_assoc 2]
        omega
      simp [extra, zero, Nat.sub_sub]
    · omega
  · rw [if_neg hnd, Nat.min_eq_right (by omega), if_neg (by omega)]
    have eq : free (jumps d) (d-1) = 2*(d-1) := by
      have r := show d-2+1 = d-1 by omega
      have e := show free (jumps d) (d-2+1) = 2*(d-1) by
        rw [free, prefix_jumps (by omega), r, top, Nat.mul_div_cancel _ (by omega)]
        omega
      rwa [r] at e
    rw [eq]
    omega

theorem all_jumps {d n : Nat} (hd : 3 ≤ d) (hn : 2 ≤ n) :
    threshold d n (jumps d) < threshold d (n+1) (jumps d) ↔ n ≤ d := by
  rw [jump_values hd hn, jump_values hd (show 2 ≤ n+1 by omega)]
  have pos := Nat.mul_pos (show 0 < 2*(d-1) by omega) (show 0 < d-1 by omega)
  repeat' first | omega | split

theorem stable {d n : Nat} (b : Nat → Nat) (hd : 3 ≤ d) (hn : d < n) :
    threshold d n b = threshold d (d+1) b := by
  simp only [threshold, if_neg (show n ≠ 2 by omega), if_neg (show d+1 ≠ 2 by omega),
    if_neg (show ¬ n-1 ≤ d-2 by omega), if_neg (show ¬ d+1-1 ≤ d-2 by omega),
    Nat.min_eq_right (show d-1 ≤ n-1-1 by omega),
    Nat.min_eq_right (show d-1 ≤ d+1-1-1 by omega)]

/-- With two budgets, keep the saturated case even at n=d for prescribed axes. -/
def splitTest (d n l a b h : Nat) : Prop :=
  if l = 1 then h ≤ b else
  let t := h-a
  ∃ j, 1 ≤ j ∧ j < d ∧ j ≤ l ∧
    t*j + (if j = n-1 then h-b-t-t else 0) ≤ (if j = d-1 then a else b)

theorem directions {d n l a b h : Nat} (hd : 3 ≤ d)
    (hl : 1 ≤ l) (hk : l ≤ n-1) :
    splitTest d n l a b h ↔
      if l = 1 then h ≤ b else
        h ≤ a+b ∨ (d < n ∧ d-1 ≤ l ∧ (h-a)*(d-1) ≤ a) := by
  by_cases one : l = 1
  · simp [splitTest, one]
  simp only [splitTest, if_neg one]
  constructor
  · rintro ⟨j, hp, hj, hjl, cost⟩
    by_cases small : h ≤ a+b
    · exact .inl small
    have low := Nat.mul_le_mul_left (h-a) hp
    rw [Nat.mul_one] at low
    have top : j = d-1 := by
      apply Classical.byContradiction
      intro neq
      rw [if_neg neq] at cost
      omega
    rw [if_pos top] at cost
    have big : d < n := by
      have pair := Nat.mul_le_mul_left (h-a) (show 2 ≤ j by omega)
      rw [Nat.mul_two] at pair
      split at cost <;> omega
    rw [top] at cost
    exact .inr ⟨big, by omega, by omega⟩
  · rintro (small | ⟨big, size, cost⟩)
    · refine ⟨1, by omega, by omega, hl, ?_⟩
      rw [if_neg (show 1 ≠ n-1 by omega), if_neg (show 1 ≠ d-1 by omega), Nat.mul_one]
      omega
    · refine ⟨d-1, by omega, by omega, size, ?_⟩
      rw [if_neg (show d-1 ≠ n-1 by omega), if_pos rfl, Nat.add_zero]
      exact cost

/-- Total of t on the first k vertices, indexed from 0. -/
def total (t : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total t k + t k

theorem total_base {t : Nat → Nat} {k u : Nat} (low : ∀ i, i < k → u ≤ t i) :
    u*k ≤ total t k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    have := ih (fun i hi => low i (by omega))
    have := low k (by omega)
    rw [total, Nat.mul_succ]
    omega

theorem total_one {t : Nat → Nat} {k u i : Nat} (low : ∀ l, l < k → u ≤ t l) (hi : i < k) :
    u*k + t i ≤ total t k + u := by
  induction k with
  | zero => omega
  | succ k ih =>
    have pre : ∀ l, l < k → u ≤ t l := fun l hl => low l (by omega)
    have := total_base pre
    have := low k (by omega)
    rw [total, Nat.mul_succ]
    by_cases e : i = k
    · subst i; omega
    have := ih pre (by omega)
    omega

/-- The neighbour formulation (1) has exactly the stated cost for uniform data. -/
theorem uniform_cost {k u h q c : Nat} (hk : 2 ≤ k) :
    (∃ t : Nat → Nat, total t k ≤ c ∧ (∀ i, i < k → u ≤ t i) ∧
       ∀ i, i < k → ∃ j, j < k ∧ i ≠ j ∧ h ≤ t i + t j + q) ↔
    u*k + (h-q-u-u) ≤ c := by
  constructor
  · rintro ⟨t, cost, low, adj⟩
    have base := total_base low
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨j, pj, diff, edge⟩ := adj k (by omega)
      have one := total_one (k := k) (i := j) (u := u) (t := t)
        (fun i hi => low i (by omega)) (by omega)
      rw [total] at cost base
      rw [Nat.mul_succ] at *
      omega
  · intro cap
    let t := fun i : Nat => if i = 0 then u+(h-q-u-u) else u
    have val (r : Nat) : total t (r+1) = u*(r+1) + (h-q-u-u) := by
      induction r with
      | zero => simp [total,t]
      | succ r ih =>
        rw [total, ih, Nat.mul_succ u (r+1), show t (r+1) = u by simp [t]]
        omega
    refine ⟨t, ?_, ?_, ?_⟩
    · have := val (k-1)
      rw [Nat.sub_add_cancel (by omega)] at this
      omega
    · intro i _
      dsimp [t]
      split <;> omega
    · intro i _
      by_cases e : i = 0
      · subst i
        refine ⟨1, by omega, by omega, ?_⟩
        simp [t]
        omega
      · refine ⟨0, by omega, e, ?_⟩
        simp [t,e]
        omega

/-- Single-star thresholds. k counts the factors paying a deficit. -/
theorem deficit_iff (k h a : Nat) :
    h ≤ k*(a-h) ↔ h ≤ k*a/(k+1) := by
  by_cases zero : h = 0
  · simp [zero]
  rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_succ, Nat.mul_comm h k,
      Nat.mul_sub_left_distrib]
  omega

theorem final_budget {k h a : Nat} (hk : 1 ≤ k) :
    2*h ≤ a+(k-1)*(a-h) ↔ h ≤ k*(a-h) := by
  have eq : k*(a-h) = (k-1)*(a-h) + (a-h) := by
    rw [← Nat.succ_mul, show (k-1).succ = k by omega]
  by_cases ah : a < h
  · rw [show a-h = 0 by omega, Nat.mul_zero, Nat.mul_zero]
    omega
  · omega

def sigma (d n a : Nat) : Nat :=
  if d < n then a + a/(d-1) else
  if n = d ∧ 4 ≤ d then (d-1)*a/d else (n-2)*a/(n-1)

theorem solo_iff {d n a h : Nat} (hd : 3 ≤ d) (hn : 2 ≤ n) :
    h ≤ sigma d n a ↔
    (d < n ∧ (d-1)*(h-a) ≤ a) ∨
    (n ≤ d ∧ h ≤ (n-2)*(a-h)) ∨
    (n = d ∧ 4 ≤ d ∧ 2*h ≤ a + (d-2)*(a-h)) := by
  have large := Nat.le_div_iff_mul_le (x := h-a) (y := a) (show 0 < d-1 by omega)
  rw [Nat.mul_comm (h-a)] at large
  have low := deficit_iff (n-2) h a
  rw [show n-2+1 = n-1 by omega] at low
  have high := deficit_iff (d-1) h a
  rw [show d-1+1 = d by omega] at high
  have budget := final_budget (h := h) (a := a) (show 1 ≤ d-1 by omega)
  rw [show d-1-1 = d-2 by omega] at budget
  unfold sigma
  split
  · rw [← large, Nat.sub_le_iff_le_add, Nat.add_comm (a/(d-1)) a]
    omega
  split
  · next hd' =>
      have le := Nat.mul_le_mul_right (a-h) (show n-2 ≤ d-1 by omega)
      omega
  · omega

#print axioms deficit_iff
#print axioms final_budget
#print axioms solo_iff
#print axioms total_base
#print axioms total_one
#print axioms uniform_cost

#print axioms directions
#print axioms prefix_jumps
#print axioms jump_values
#print axioms all_jumps
#print axioms stable
#print axioms boundary
#print axioms free_iff
#print axioms extra_iff
#print axioms threshold_iff
end Profile
