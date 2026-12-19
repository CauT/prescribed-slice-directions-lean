import AxisCell
/-! Telescoping a product of row corrections in the pure support model. -/
namespace Layer.Pure
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat} {c : X}
variable {a : A → Nat} {o : X → A} {R : X → X → K}
variable {T U : Tensor A X K}

variable {S : List A} {Q V : A → X → K}

theorem telescopePack (hz : IntegerMap z) (nd : S.Nodup)
    (inside : ∀ i ∈ S, Inside z m a h c o R i (fun u => Q i u - V i u)) :
    Can z m a h c o R (fun w => pack c S Q w - pack c S V w) :=
  telescopePackWith (Can z m a h c o R) (.pay fun _ => payZero hz) SliceSpan.add nd inside

theorem Can.peel {F G : Tensor A X K} (fe : Can z m a h c o R F)
    (he : Can z m a h c o R (fun w => F w - G w)) : Can z m a h c o R G := by
  simpa only [Layer.peel] using fe.sub he

end Layer.Pure
