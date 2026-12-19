import AxisTheorems

/-! Minimize the boundary charge by deleting a cheapest active axis.
Small active budgets expose an arbitrarily large gap between allowing
integral multi-star entries and forbidding them. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n h : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int}
variable {a : Fin d → Nat} {slots : List (Fin d)} {w : Fin d}

theorem axisLowDirections (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 4 ≤ d) (hh : 1 ≤ h)
    (nd : slots.Nodup) (len : slots.length = d-1) (out : w ∉ slots)
    {l : Fin d} (hl : l ∈ slots) (least : ∀ i ∈ slots, a l ≤ a i)
    (cap : axisMax a slots ≤ h) (c : Fin d) :
    (∃ Z G : Tensor (Fin d) (Fin d) K, AxisSupport z m a h c Z G ∧
       Realizes slots Z ∧ Minimum (d-1) Z) ↔
      (d-1)*h + a l + axisMax a slots ≤ total a slots + a w :=
  (axisClassification hz hm hh (by omega) (by omega) a c len).trans
    (axisLowTable hd hh nd len out hl least cap)

/-- A gap of size s when there is an active zero, the maximum is s and
the active sum is 2s. This includes two equal nonzero active budgets. -/
theorem axisDoublePeak (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 4 ≤ d) (hh : 1 ≤ h)
    (nd : slots.Nodup) (len : slots.length = d-1) (out : w ∉ slots)
    {s : Nat} (sh : s ≤ h) (zero : ∃ j ∈ slots, a j = 0)
    (peak : axisMax a slots = s) (sum : total a slots = 2*s) (c : Fin d) :
    (∃ Z G : Tensor (Fin d) (Fin d) K, AxisSupport z m a h c Z G ∧
       Realizes slots Z ∧ Minimum (d-1) Z) ↔ (d-1)*h ≤ a w + s := by
  obtain ⟨j,hj,eq⟩ := zero
  rw [axisLowDirections hz hm hd hh nd len out hj (by intro i _; omega)
      (by omega) c,peak,sum,eq]
  omega

theorem axisTwoUnitDirections (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 4 ≤ d) (hh : 2 ≤ h)
    (nd : slots.Nodup) (len : slots.length = d-1) (out : w ∉ slots)
    (cap : ∀ i ∈ slots, a i ≤ 1) (sum : total a slots = 2) (c : Fin d) :
    (∃ Z G : Tensor (Fin d) (Fin d) K, AxisSupport z m a h c Z G ∧
       Realizes slots Z ∧ Minimum (d-1) Z) ↔ (d-1)*h ≤ a w + 1 := by
  have zero : ∃ j ∈ slots, a j = 0 := by
    apply Classical.byContradiction
    intro no
    have pos := graphMonoTotal (p:=fun _ => 1) (q:=a) (S:=slots)
      (fun i hi => Nat.pos_of_ne_zero fun e => no ⟨i,hi,e⟩)
    rw [graphConstTotal,Nat.one_mul] at pos
    omega
  have peak : axisMax a slots = 1 := by
    have le := axisMax_le.mpr cap
    by_cases high : 1 ≤ axisMax a slots
    · omega
    have small := graphMonoTotal (p:=a) (q:=fun _ => 0) (S:=slots) (axisMax_le.mp (by omega))
    rw [graphConstTotal,Nat.zero_mul] at small
    omega
  exact axisDoublePeak hz hm hd (by omega) nd len out (by omega) zero peak sum c

/-- Integer part of the comparison with the transformed height test.
Here N=d-1, u is the positive part of the scalar valuation, and r is the
largest sum of column valuations for one of the three letters of the word.
The height theorem itself is external to this development. -/
theorem axisHeightScalar {N u r h : Nat} (many : 3 ≤ N)
    (cap : N*h - 2 ≤ 3*r + u) : h ≤ (N-1)*u + min h r := by
  have := Nat.mul_le_mul_right h many
  have := Nat.mul_le_mul_right u (show 2 ≤ N-1 by omega)
  omega

/-- Larger gaps: e=N*h-2*s is at least 3*h in dimension five and up. -/
theorem axisHeightScaled {N u r h s : Nat} (many : 4 ≤ N) (small : 2*s ≤ h)
    (cap : N*h - 2*s ≤ 3*r + u) : h ≤ (N-1)*u + min h r := by
  have := Nat.mul_le_mul_right h many
  have := Nat.mul_le_mul_right u (show 1 ≤ N-1 by omega)
  omega

/-- Four axes. Either two diagonal charges fit on one axis, or the
fourth pure tensor has enough divisibility outside any two or all three
planes. Here u,k are the positive and negative parts of the valuation
of the scalar and a,b,c are the three group sums. -/
theorem axisHeightFour {a b c h e u k : Nat}
    (ha : a < h) (hb : b < h) (hc : c < h) (hk : k ≤ h) (sign : u = 0 ∨ k = 0)
    (large : 2*h ≤ e) (pole : e ≤ a+b+c+u) :
    let t := h+u-k
    let D := a+b+c-e
    let x := min k a
    let y := min k b
    let z := min k c
    ((h-a)+(h-b) ≤ t ∨ (h-a)+(h-c) ≤ t ∨ (h-b)+(h-c) ≤ t) ∨
      (u = 0 ∧ D < x ∧ D < y ∧ D < z ∧
       h+k+2*D ≤ 2*(x+y) ∧ h+k+2*D ≤ 2*(x+z) ∧ h+k+2*D ≤ 2*(y+z) ∧
       h+2*D ≤ x+y+z) := by
  omega

end Layer
