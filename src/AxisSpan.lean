import AxisSpec
import BuildAll
/-! Pure errors can be paid by a legal single star or by a multiple of the precision. -/
namespace Layer.Pure
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat} {c : X}
variable {a : A → Nat} {o : X → A} {R : X → X → K}
variable {T U : Tensor A X K}

def Pay (z : Int → K) (m : Int) (a : A → Nat) (h : Nat) (c : X)
    (w : A → X) (u : K) : Prop :=
  (∀ i, w i = c → Grid z m (a i) u) ∧
  (¬ (OpenCell c w ∧ Solo c w) → Multiple z (m^h) u)

abbrev Can (z : Int → K) (m : Int) (a : A → Nat) (h : Nat) (c : X)
    (o : X → A) (R : X → X → K) := SliceSpan (Pay z m a h c) c o R

variable {w : A → X} {u v : K}

theorem payZero (hz : IntegerMap z) : Pay z m a h c w 0 :=
  ⟨fun _ _ => grid0 hz,fun _ => ⟨0,by rw [Int.mul_zero,hz.zero]⟩⟩

omit [Laws K] in
theorem payMulti (hz : IntegerMap z) (p : Multiple z (m^h) u) : Pay z m a h c w u := by
  refine ⟨fun _ _ => ?_,fun _ => p⟩
  obtain ⟨v,rfl⟩ := p
  exact ⟨_,(hz.mul ..).symm⟩

theorem Pay.add (hz : IntegerMap z) (p : Pay z m a h c w u) (q : Pay z m a h c w v) :
    Pay z m a h c w (u+v) := by
  constructor
  · intro i hi
    obtain ⟨x,hx⟩ := p.1 i hi
    obtain ⟨y,hy⟩ := q.1 i hi
    exact ⟨x+y,by rw [dist,hx,hy,hz.add]⟩
  intro no
  obtain ⟨t,rfl⟩ := p.2 no
  obtain ⟨d,rfl⟩ := q.2 no
  exact ⟨t+d,by rw [Int.mul_add,hz.add]⟩

theorem Pay.sub (hz : IntegerMap z) (p : Pay z m a h c w u) (q : Pay z m a h c w v) :
    Pay z m a h c w (u-v) := by
  refine ⟨fun i hi => Grid.sub hz (p.1 i hi) (q.1 i hi),?_⟩
  intro no
  obtain ⟨t,rfl⟩ := p.2 no
  obtain ⟨d,rfl⟩ := q.2 no
  exact ⟨t-d,by rw [Int.mul_sub,hz.sub]⟩

/-- Collect all terms associated to each label into a single slice. -/
theorem Can.weave (hz : IntegerMap z) (labels : List X) (nd : (c::labels).Nodup)
    (all : ∀ x, x ∈ c::labels) (work : Can z m a h c o R T) :
    ∃ g, (∀ x, Away (o x) (g x)) ∧ ∀ w, Pay z m a h c w (T w - Weave o R g labels w) :=
  work.collect (payZero hz) (Pay.add hz) (Pay.sub hz) labels nd all

theorem Can.sum (hz : IntegerMap z) (l : List X) (F : X → Tensor A X K)
    (hf : ∀ x, x ∈ l → Can z m a h c o R (F x)) :
    Can z m a h c o R (fun w => total (fun x => F x w) l) := by
  induction l with
  | nil => exact .pay fun _ => payZero hz
  | cons x l ih =>
    exact .add (hf x (by simp)) (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))

/-- Synthesize Z and G from the diagonal. Off the allowed cells, G absorbs
all errors. The list of axes retains its original order and multiplicity. -/
theorem finishBuild (hz : IntegerMap z) (labels : List X) (nd : (c::labels).Nodup)
    (all : ∀ x, x ∈ c::labels) (start : A)
    (work : ∀ x, Can z m a h c o R (atom x)) :
    ∃ Z G : Tensor A X K, AxisSupport z m a h c Z G ∧ Realizes (labels.map o) Z := by
  let D : Tensor A X K := fun w => total (fun x => atom x w) (c::labels)
  have can : Can z m a h c o R D := Can.sum hz (c::labels) atom (fun x _ => work x)
  obtain ⟨g,away,err⟩ := can.weave hz labels nd all
  let Z := Weave o R g labels
  let G := fun w => if OpenCell c w ∧ Solo c w then 0 else D w - Z w
  have eq (w) : D w = atom (w start) w := uniqueSum (c::labels) nd _ (all _) _ (by
    intro y ne
    exact if_neg fun bad => ne (bad start).symm)
  have good (w) : Z w + (D w - Z w) = D w := by rw [addC,subAdd]
  refine ⟨Z,G,⟨?_,?_,?_⟩,?_⟩
  · intro w; dsimp only [G]
    split
    · exact ⟨0,by rw [Int.mul_zero,hz.zero]⟩
    · exact (err w).2 ‹_›
  · intro x
    have no : ¬ (OpenCell c (fun _ : A => x) ∧ Solo c (fun _ : A => x)) := by
      rintro ⟨⟨⟨_,_,ne⟩,_⟩,_⟩; exact ne rfl
    rw [show G (fun _ => x) = _ from if_neg no,good,eq,atom]
    exact if_pos (fun _ => rfl)
  · intro w i j ne live
    have zer : D w = 0 := by
      rw [eq,atom]; exact if_neg fun same => ne ((same i).trans (same j).symm)
    by_cases op : OpenCell c w ∧ Solo c w
    · refine ⟨op.1.2,op.2,?_⟩
      intro k hk
      have paid := (err w).1 k hk
      rw [show G w = _ from if_pos op,addZ]
      have eq' : D w - (D w - Z w) = Z w := peel _ _
      rw [← eq']
      apply Grid.sub hz _ paid
      rw [zer]
      exact grid0 hz
    exact False.elim (live (by rw [show G w = _ from if_neg op,good,zer]))
  · exact Weave.realizes labels R away

theorem Can.transport (ok : Can z m a h c o R U)
    (err : ∀ w, Pay z m a h c w (T w - U w)) : Can z m a h c o R T :=
  ok.adjust err

def Inside (z : Int → K) (m : Int) (a : A → Nat) (h : Nat) (c : X)
    (o : X → A) (R : X → X → K) (i : A) (v : X → K) : Prop :=
  SpanRow (Pay z m a h c) c o R i v

omit [Laws K] [OfNat K 0] [OfNat K 1] in
theorem Inside.seed (x : X) (hx : x ≠ c) {i : A} (place : o x = i) :
    Inside z m a h c o R i (R x) :=
  SpanRow.seed x hx place

theorem Inside.scale {i : A} {v : X → K} (iv : Inside z m a h c o R i v) (p : K) :
    Inside z m a h c o R i (fun u => p * v u) :=
  SpanRow.scale iv p

theorem Inside.sub {i : A} {v w : X → K}
    (iv : Inside z m a h c o R i v) (iw : Inside z m a h c o R i w) :
    Inside z m a h c o R i (fun u => v u - w u) :=
  SpanRow.sub iv iw

theorem Inside.zero (hz : IntegerMap z) (i : A) :
    Inside z m a h c o R i (fun _ => 0) := by
  intro g _
  exact .pay (fun w => by rw [mulC,mulZ]; exact payZero hz)

end Layer.Pure
