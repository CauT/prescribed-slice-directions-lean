import LayerSpec

/-! Two sections of the order-three witness, with x=0, y=1, u=2, star=3.
The matrices read the first coordinate as output, the second as input.
Only the three rows used by the obstruction are needed. -/
namespace Layer
open Diagonal Bands

def word3 (i j k : Fin 4) (a : Fin 3) : Fin 4 :=
  if a = 0 then i else if a = 1 then j else k

def TwoSections {K : Type} [Sub K] [OfNat K 0] [OfNat K 1]
    (Z : Tensor (Fin 3) (Fin 4) K) (p b : K) : Prop :=
  ∀ j : Fin 4,
    Z (word3 0 j 0) = (if j = 0 then 1 else 0) ∧
    Z (word3 1 j 0) = (if j = 3 then b else 0) ∧
    Z (word3 3 j 0) = (if j = 1 then p else if j = 2 then 0-b else 0) ∧
    Z (word3 1 j 1) = (if j = 1 then 1 else 0) ∧
    Z (word3 0 j 1) = (if j = 3 then b else 0) ∧
    Z (word3 3 j 1) = (if j = 0 then p else if j = 2 then 0-b else 0)

end Layer
