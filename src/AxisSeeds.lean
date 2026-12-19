import AxisPack
/-! Choose a fixed slot for every ordinary label, including the spare. -/
namespace Layer.Pure
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat} {c : X}
variable {a : A → Nat} {o : X → A} {R : X → X → K}
variable {T U : Tensor A X K}

variable {S : List A} {x : A → X} {t : A → Int} {f : A → X → Prop}

def Sound (z : Int → K) (m : Int) (a : A → Nat) (h : Nat) (c : X) (o : X → A) :=
  ∃ R, ∀ u, Can z m a h c o R (atom u)

def Active (z : Int → K) (m : Int) (a : A → Nat) (h : Nat) (c : X) (o : X → A)
    (R : X → X → K) (S : List A) (x : A → X) (t : A → Int) (f : A → X → Prop) :=
  ∀ i ∈ S, Inside z m a h c o R i (stem z m h c (x i) (powZ z m (t i)) (f i))

theorem buildSeeds (hz : IntegerMap z)
    (xc : ∀ i ∈ S, x i ≠ c) (place : ∀ i ∈ S, o (x i) = i)
    (y : X) (p : K) (g : X → Prop) (spare : ∀ i ∈ S, x i ≠ y)
    (pay : ∀ R, Active z m a h c o R S x t f →
      (y ≠ c → Inside z m a h c o R (o y) (stem z m h c y p g)) →
      Can z m a h c o R (atom c) ∧
      (∀ i ∈ S, Can z m a h c o R (tip c (x i) i (powZ z m (t i)))) ∧
      (y ≠ c → Can z m a h c o R (tip c y (o y) p))) :
    Sound z m a h c o :=
  SliceSpan.seeds (f:=f) hz (payZero hz) (payMulti hz)
    (fun i => powZ z m (t i)) xc place y p g spare pay

end Layer.Pure
