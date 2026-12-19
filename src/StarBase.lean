import Diagonal
import Bands
import Tabulate

/-! Slices with a distinguished label. A free row prescribes one
coordinate of a linear functional annihilating the chosen slices. -/
namespace Star
open Diagonal Diagonal.Laws Bands
open scoped Classical
variable {A X : Type} {K : Type}

noncomputable def factors (bs : List (Piece A X K)) (i : A) : List (X → K) :=
  (bs.filter (fun p => decide (p.axis = i))).map Piece.first

variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]

def Represents (bs : List (Piece A X K)) (T : Tensor A X K) : Prop :=
  ∀ x, T x = total (fun p : Piece A X K => p.value x) bs

def Perp (xl : List X) (fs : List (X → K)) (v : X → K) : Prop :=
  ∀ f, f ∈ fs → total (fun j => v j * f j) xl = 0

structure Frame (E : K → Prop) (l : List X) (c : X) (fs : List (X → K)) where
  free : List X
  nd : free.Nodup
  sub : ∀ x, x ∈ free → x ∈ l
  count : l.length ≤ free.length + fs.length
  row : X → X → K
  coeff : ∀ x, x ∈ c :: free → ∀ j, j ∈ c :: free → row x j = if j = x then 1 else 0
  safe : ∀ x, x ∈ free → ∀ j, j ∈ c :: l → Safe E (row x j)
  kill : ∀ x, x ∈ free → Perp (c :: l) fs (row x)
  extra : l.length = free.length + fs.length → Perp (c :: l) fs (row c)

def pairing (al : List A) (ys : List (A → X)) (T : Tensor A X K) (w : A → X → K) : K :=
  total (fun y => T y * prod (fun i => w i (y i)) al) ys

end Star
