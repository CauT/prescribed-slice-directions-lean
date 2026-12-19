import AxisSpan
/-! Diagonal rows and one-star corrections with signed exponents. -/
namespace Layer.Pure
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat} {c : X}
variable {a : A → Nat} {o : X → A} {R : X → X → K}
variable {T U : Tensor A X K}

variable {x u : X} {i j : A} {p q : K}

theorem closeAtom (hz : IntegerMap z) (xc : x ≠ c)
    {f : X → Prop} (si : Inside z m a h c o R i (stem z m h c x p f))
    (handle : Can z m a h c o R (tip c x i p)) :
    Can z m a h c o R (atom x) :=
  SliceSpan.close hz (payZero hz) (payMulti hz) xc si handle

theorem silentAtom (hz : IntegerMap z) (xc : x ≠ c)
    {f : X → Prop} (si : Inside z m a h c o R i (stem z m h c x 0 f)) :
    Can z m a h c o R (atom x) :=
  closeAtom hz xc si (.pay (fun w => by simp only [tip,subS,ite_self]; exact payZero hz))

variable {w : A → X}
omit [Laws K] [Add K] [Sub K] [OfNat K 0] [OfNat K 1] in
theorem payTip (ha : Axes3 A) (ij : i ≠ j) (xc : x ≠ c)
    (wi : w i = c) (wj : w j ≠ x) (eq : ∀ k, k ≠ i → k ≠ j → w k = x)
    (n : w j ≠ c) (grid : Grid z m (a i) p) :
    Pay z m a h c w p := by
  have solo (k) (ki : k ≠ i) : w k ≠ c := by
    by_cases kj : k = j
    · rwa [kj]
    exact fun e => xc ((eq k ki kj).symm.trans e)
  refine ⟨?_,fun no => False.elim (no ⟨freeTip ha ij xc wi wj eq, i,wi,solo⟩)⟩
  intro k wk
  have same : k = i := Classical.byContradiction fun ne => solo k ne wk
  rwa [same]

/-- Reading a scaled row. Only the star entry can exceed the receiving
single-star budget, and its coefficient is given explicitly below. -/
theorem scaledHit (hz : IntegerMap z) (hm : 2 ≤ m) (t : Int)
    (ok : (h:Int) - a i ≤ t) {y : X} (yc : y ≠ c) (xy : x ≠ y) (xc : x ≠ c)
    {f : X → Prop} (si : Inside z m a h c o R j (stem z m h c y p f)) :
    ∃ L, Inside z m a h c o R j L ∧
      (∀ u, u ≠ c → Grid z m (a i) (L u)) ∧
      L x = (if f x then 0-powZ z m t else 0) ∧
      L c = 0-powZ z m (t-h)*p :=
  SpanRow.scaled hz hm t ok yc xy xc si

end Layer.Pure
