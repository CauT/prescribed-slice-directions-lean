import LayerSpec

/-! An arbitrary mask and one denominator exponent per word. Only words
containing the entire alphabet can occur off the diagonal of Z + G. -/
namespace Layer
open Diagonal Bands Star
variable {A X K : Type}
variable [Add K] [Mul K] [OfNat K 0] [OfNat K 1]

def AlphabetSupport (z : Int → K) (m : Int) (W : (A → X) → Prop)
    (b : (A → X) → Nat) (h : Nat) (Z G : Tensor A X K) : Prop :=
  (∀ y, Multiple z (m^h) (G y)) ∧
  (∀ x, Z (fun _ => x) + G (fun _ => x) = 1) ∧
  ∀ y, ∀ i j, y i ≠ y j → Z y + G y ≠ 0 →
    W y ∧ (∀ t, ∃ i, y i = t) ∧ ∃ p : Int, z (m ^ b y) * (Z y + G y) = z p

def AlphabetFit (W : (A → X) → Prop) (b : (A → X) → Nat) (h : Nat)
    (slots : List A) : Prop :=
  slots.Nodup ∧ ∃ y, W y ∧ (∀ t, ∃ i, y i = t) ∧
    (∃ t, ∀ i, i ∈ slots ↔ y i ≠ t) ∧ slots.length * h ≤ b y

end Layer
