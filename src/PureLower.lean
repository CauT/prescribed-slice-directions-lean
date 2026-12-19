import AxisTheorems
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat}
/-- Uniform single-star support is the constant profile, including d=n=3. -/
theorem pureOnSupport (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : 2 ≤ n) (a : Nat) (c : Fin n) :
    let r := if h ≤ _root_.Profile.sigma d n a then n-1 else n
    (∀ Z G : Tensor (Fin d) (Fin n) K, Pure z m a h c Z G → ∀ k, Uses k Z → r ≤ k) ∧
    ∃ Z G : Tensor (Fin d) (Fin n) K, Pure z m a h c Z G ∧ Minimum r Z := by
  simpa only [axisThreshold_uniform hd hn,axisSupport_uniform (z:=z) (d:=d) (c:=c)] using
    axisMinimum hz hm hh hd hn (fun _ => a) c

theorem pureMinimum (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : 2 ≤ n) (a : Nat) (c : Fin n) :
    let r := if h ≤ _root_.Profile.sigma d n a then n-1 else n
    (∀ Z G : Tensor (Fin d) (Fin n) K, SingleSupport z m a h c Z G → ∀ k, Uses k Z → r ≤ k) ∧
    ∃ Z G : Tensor (Fin d) (Fin n) K, SingleSupport z m a h c Z G ∧ Minimum r Z := by
  simpa only [pure_iff hz hd] using pureOnSupport hz hm hh hd hn a c

variable {a : Nat}

/-- Full lower bound for the pure single-star model. -/
theorem soloLower {Z G : Tensor (Fin d) (Fin n) K} {c : Fin n}
    (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h) (hd : 3 ≤ d) (hn : 2 ≤ n)
    (ok : SingleSupport z m a h c Z G) (k : Nat) (u : Uses k Z) :
    (if h ≤ _root_.Profile.sigma d n a then n-1 else n) ≤ k := by
  exact (pureMinimum hz hm hh hd hn a c).1 Z G ok k u

theorem soloNecessary {Z G : Tensor (Fin d) (Fin n) K} {c : Fin n}
    (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h) (hd : 3 ≤ d) (hn : 2 ≤ n)
    (le : n ≤ d) (ok : SingleSupport z m a h c Z G)
    (u : Uses (n-1) Z) : h ≤ _root_.Profile.sigma d n a := by
  clear le
  have bound := soloLower hz hm hh hd hn ok _ u
  split at bound
  · assumption
  · omega

end Layer
