import AxisCell

/-! Paying a single-star output by subtracting two rows. At the far end of the
pair, both the other isolated star and the double star must be multiples of
the precision. In particular the first correction can itself have a pole. -/
namespace Layer.Pure
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat} {c : X}
variable {a : A → Nat} {o : X → A} {R : X → X → K}
variable {x : X} {i j : A} {p : K}

theorem pairedTip (hz : IntegerMap z) (ha : Axes3 A) (ij : i ≠ j) (xc : x ≠ c)
    {E F : X → K} (left : Inside z m a h c o R j E)
    (right : Inside z m a h c o R i F)
    (ex : E x = 0-p) (fx : Multiple z (m^h) (F x))
    (ge : ∀ t, t ≠ c → Grid z m (a i) (E t))
    (gf : ∀ t, t ≠ c → Grid z m (a j) (F t))
    (pair : Multiple z (m^h) (E c - F c)) :
    Can z m a h c o R (tip c x i p) := by
  apply SliceSpan.cancelPair (payZero hz) (Pay.sub hz) ij xc left right ex
  · exact fun wi wjx ok wj => payTip ha ij xc wi wjx ok wj (ge _ wj)
  · intro w wj ok wi
    by_cases wix : w i = x
    · rw [wix]; exact payMulti hz fx
    exact payTip ha ij.symm xc wj wix ok wi (gf _ wi)
  · exact fun _ _ _ => payMulti hz pair

end Layer.Pure
