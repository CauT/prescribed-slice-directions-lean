import AlphabetTheorems
import AxisGap

/-! Independent denominator caps for single stars, with a positive
divisibility requirement on the remaining allowed off-diagonal words. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d h b : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int}

def MidSupport (z : Int → K) (m : Int) (a : A → Nat) (b h : Nat)
    (c : X) (Z G : Tensor A X K) : Prop :=
  (∀ y, Multiple z (m^h) (G y)) ∧
  (∀ x, Z (fun _ => x) + G (fun _ => x) = 1) ∧
  ∀ y, ∀ i j, y i ≠ y j → Z y + G y ≠ 0 →
    Allowed c y ∧
    (∀ k, y k = c → (∀ r, r ≠ k → y r ≠ c) →
      ∃ p : Int, z (m ^ a k) * (Z y + G y) = z p) ∧
    (¬ Solo c y → Multiple z (m^b) (Z y + G y))

variable {a : Fin d → Nat} {c : Fin d} {Z G : Tensor (Fin d) (Fin d) K}

theorem MidSupport.valid (hz : IntegerMap z) (hd : 3 ≤ d)
    (ok : MidSupport z m a b h c Z G) : Valid z m (axisBudget a) h c Z G := by
  apply (support_iff hz hd).mpr
  apply (axisIntegral_words hz).mpr
  refine ⟨ok.1,ok.2.1,?_⟩
  intro y i j ne nz
  obtain ⟨allow,solo,multi⟩ := ok.2.2 y i j ne nz
  refine ⟨allow,solo,fun ns => ?_⟩
  obtain ⟨k,hk⟩ := multi ns
  exact ⟨_,hk⟩

theorem MidSupport.off {s : Scale K} (bh : b ≤ h)
    (ok : MidSupport s.z s.m a b h c Z G) :
    ∀ y i j, y i ≠ y j → ¬ Solo c y → Level s b (Z y) := by
  intro y i j ne ns
  have big : Level s b (Z y + G y) := by
    by_cases e : Z y + G y = 0
    · rw [e]; exact s.zero _
    exact s.multiply b ((ok.2.2 y i j ne e).2.2 ns)
  simpa only [addSub] using big.sub ((s.multiply h (ok.1 y)).down (by omega))

end Layer
