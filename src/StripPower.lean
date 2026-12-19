import StripForm

/-! Integral divisibility and uniform rescaling for the strip contraction. -/

namespace Bands
open Diagonal Diagonal.Laws Strip
universe u
variable {A P : Type} {r n : Nat} {K : Type u}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {j k : Nat}

theorem intPowerAdd (m : Int) (j k : Nat) : m^(j+k) = m^j * m^k := by
  induction k with
  | zero => rw [Int.pow_zero, Int.mul_one, Nat.add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, Int.pow_succ, ih, Int.pow_succ m k, Int.mul_assoc]

theorem intPowerPos (hm : 2 ≤ m) (k : Nat) : 0 < m^k := by
  induction k with
  | zero => rw [Int.pow_zero]; decide
  | succ k ih => rw [Int.pow_succ]; exact Int.mul_pos ih (by omega)

omit [Laws K] in
theorem powerProduct (hz : IntegerMap z) {x y : K}
    (hx : Multiple z (m^j) x) (hy : Multiple z (m^k) y) :
    Multiple z (m^(j+k)) (x*y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  refine ⟨a*b, ?_⟩
  rw [← hz.mul, intPowerAdd, Int.mul_assoc, Int.mul_left_comm a, ← Int.mul_assoc]

omit [Laws K] in
theorem powerProd (hz : IntegerMap z) (m : Int) (j : Nat) (f : P → Bool) (g : P → K)
    (factor : ∀ p, Multiple z (m^(if f p then j else 0)) (g p)) (ps : List P) :
    Multiple z (m^(j*(ps.filter f).length)) (prod g ps) := by
  induction ps with
  | nil =>
    refine ⟨1, ?_⟩
    simp only [prod, List.filter_nil, List.length_nil, Nat.mul_zero, Int.pow_zero,
      Int.mul_one, hz.one]
  | cons p ps ih =>
    have step := powerProduct hz (factor p) ih
    rw [prod]
    by_cases hp : f p = true
    · rw [List.filter_cons_of_pos hp, List.length_cons, Nat.mul_succ, Nat.add_comm]
      rwa [if_pos hp] at step
    · rw [List.filter_cons_of_neg hp]
      rwa [if_neg hp, Nat.zero_add] at step

omit [Laws K] in
theorem multipleTotal (hz : IntegerMap z) (l : List P) (f : P → K)
    (hf : ∀ p, Multiple z m (f p)) : Multiple z m (total f l) := by
  induction l with
  | nil => exact ⟨0, by rw [total, Int.mul_zero, hz.zero]⟩
  | cons x l ih =>
    obtain ⟨a, ha⟩ := hf x
    obtain ⟨b, hb⟩ := ih
    exact ⟨a+b, by rw [total, ha, hb, Int.mul_add, hz.add]⟩

omit [Laws K] in
/-- Selected slots contribute one full power each. The sign weights are integral. -/
theorem powerForm (hz : IntegerMap z) (m : Int) (j : Nat)
    (l : List (Table A r n)) (w : Table A r n → K)
    (bits : ∀ x, w x = 0 ∨ w x = 1 ∨ w x = 0-1)
    (U V : Tensor A (Fin n) K)
    (hu : ∀ y, ∃ k : Int, U y = z k) (hv : ∀ y, Multiple z (m^j) (V y))
    (f : Slot r n → Bool) :
    Multiple z (m^(j*((slots r n).filter f).length))
      (form l w (fun p => if f p then V else U)) := by
  apply multipleTotal hz
  intro x
  have hw : Multiple z (m^0) (w x) := by
    rw [Int.pow_zero]
    rcases bits x with h | h | h
    · exact ⟨0, by rw [h, Int.one_mul, hz.zero]⟩
    · exact ⟨1, by rw [h, Int.one_mul, hz.one]⟩
    · exact ⟨0-1, by rw [h, Int.one_mul, hz.sub, hz.zero, hz.one]⟩
  unfold term
  rw [← Nat.zero_add (j * ((slots r n).filter f).length)]
  apply powerProduct hz hw
  apply powerProd hz m j f
  intro p
  change Multiple z (m^(if f p then j else 0)) ((if f p then V else U) (readAt x p))
  by_cases hp : f p = true
  · rw [if_pos hp, if_pos hp]
    exact hv _
  · rw [if_neg hp, if_neg hp, Int.pow_zero]
    obtain ⟨a, ha⟩ := hu (readAt x p)
    exact ⟨a, by rw [Int.one_mul, ha]⟩

theorem scaleProd (ps : List P) (f : P → K) (hz : IntegerMap z) (m : Int) (j : Nat) :
    prod (fun p => z (m^j) * f p) ps = z (m^(j*ps.length)) * prod f ps := by
  induction ps with
  | nil => rw [prod, prod, List.length_nil, Nat.mul_zero, Int.pow_zero, hz.one, mulO]
  | cons p ps ih =>
    rw [prod, ih, prod, List.length_cons, Nat.mul_succ, Nat.add_comm, intPowerAdd,
      hz.mul, mulA, Diagonal.swap (f p), ← mulA]

theorem scaleForm (l : List (Table A r n)) (w : Table A r n → K)
    (T : Tensor A (Fin n) K) (hz : IntegerMap z) (m : Int) (j : Nat) :
    form l w (fun _ y => z (m^j) * T y) = z (m^(j*(r*n))) * form l w (fun _ => T) := by
  unfold form
  induction l with
  | nil => rw [total, total, mulZ]
  | cons x l ih =>
    rw [total, total, ih, dist]
    have factor := scaleProd (slots r n) (fun p => T (readAt x p)) hz m j
    rw [slots_len] at factor
    unfold term
    rw [factor, Diagonal.swap (w x)]

omit [Laws K] in
/-- A strictly higher power of a positive nonunit cannot divide a lower one. -/
theorem powerImpossible (hz : IntegerMap z) (hm : 2 ≤ m) (lt : k < j) :
    ¬ Multiple z (m^j) (z (m^k)) := by
  rintro ⟨a, ha⟩
  have eq := hz.inj _ _ ha
  let t := j-k-1
  have exp : j = k+(t+1) := by dsimp [t]; omega
  rw [exp, intPowerAdd, Int.pow_succ, Int.mul_comm (m^t) m, Int.mul_assoc,
    Int.mul_assoc] at eq
  have unit := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (intPowerPos hm k))
    ((Int.mul_one (m^k)).trans eq)
  apply (multipleNoise hz hm).proper
  exact ⟨m^t*a, by rw [← unit, hz.one]⟩

end Bands
