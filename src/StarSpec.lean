import StarBase

/-! Off the diagonal, errors must touch the chosen label. They cannot
replace just one copy of an ordinary label by the chosen label. -/
namespace Star
open Diagonal Bands
variable {A X K : Type}

def Allowed (c : X) (y : A → X) : Prop :=
  (∃ i, y i = c) ∧ (∀ i, y i = c → ∀ t, t ≠ c → ¬ (∀ j, j ≠ i → y j = t))

variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1]

def Admissible (z : Int → K) (m : Int) (b h : Nat) (c : X) (Z G : Tensor A X K) : Prop :=
  (∀ y, ∃ k : Int, z (m^b) * Z y = z k) ∧
  (∀ y, Multiple z (m^h) (G y)) ∧
  (∀ x, Z (fun _ => x) + G (fun _ => x) = 1) ∧
  (∀ y, ∀ i j, y i ≠ y j → Z y + G y ≠ 0 → Allowed c y)

end Star
