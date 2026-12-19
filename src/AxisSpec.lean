import GraphDirections
/-! Pure single-star support with an independent denominator bound at each axis. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat}

def AxisSupport (z : Int → K) (m : Int) (a : A → Nat) (h : Nat)
    (c : X) (Z G : Tensor A X K) : Prop :=
  (∀ y, Multiple z (m^h) (G y)) ∧
  (∀ x, Z (fun _ => x) + G (fun _ => x) = 1) ∧
  ∀ y, ∀ i j, y i ≠ y j → Z y + G y ≠ 0 →
    Allowed c y ∧ Solo c y ∧ ∀ k, y k = c → ∃ v : Int, z (m ^ a k) * (Z y + G y) = z v

/-- A or B. The selected set leaves at least one unused ordinary label. -/
def AxisSpare (a : Fin d → Nat) (h : Nat) (slots : List (Fin d)) : Prop :=
  ∃ S : List (Fin d), S.Nodup ∧ S ≠ [] ∧ (∀ i ∈ S, i ∈ slots) ∧
    S.length < slots.length ∧
    ((S.length + 2 ≤ d ∧ (S.length + 1) * h ≤ total a S) ∨
     (S.length + 1 = d ∧ ∃ w, w ∉ S ∧ S.length * h ≤ total a S + a w))

/-- C1 or the joint C2/C3 test. In the latter, S lists the active axes except j. -/
def AxisCorner (a : Fin d → Nat) (h : Nat) (slots : List (Fin d)) : Prop :=
  slots.Nodup ∧ slots.length + 1 = d ∧ ∃ w, w ∉ slots ∧
    (slots.length * h ≤ a w ∨
      (4 ≤ d ∧ ∃ j ∈ slots, ∃ S : List (Fin d), (j :: S).Perm slots ∧
        ∃ u : Nat, u ≤ h ∧ (u = h ∨ ∀ i ∈ S, a i ≤ u) ∧
          slots.length * h + u ≤ total a S + a w))

def AxisPattern (a : Fin d → Nat) (h : Nat) (slots : List (Fin d)) : Prop :=
  (∃ i ∈ slots, ∃ j ∈ slots, i ≠ j) ∧ (AxisSpare a h slots ∨ AxisCorner a h slots)

end Layer
