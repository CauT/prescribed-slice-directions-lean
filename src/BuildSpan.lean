import LayerSpec
/-! Constructing a tensor by summing individual corrections.
Each ordinary label indexes a fixed first factor. We add the corresponding
second factors, so each label uses one slot in the final decomposition. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat} {c : X}
variable {b : Budget A} {o : X → A} {R : X → X → K}
variable {T U : Tensor A X K}

def OpenCell (c : X) (w : A → X) := (∃ i j, w i ≠ w j) ∧ Allowed c w

def Pay (z : Int → K) (m : Int) (b : Budget A) (h : Nat) (c : X)
    (w : A → X) (u : K) : Prop :=
  (∃ v, z (m ^ b (fun i => w i ≠ c)) * u = z v) ∧
    (¬ OpenCell c w → Multiple z (m^h) u)

/-! Membership in a span of fixed slices, modulo a word-dependent error.
Both support models use the same rows and the same summation argument. -/
inductive SliceSpan (P : (A → X) → K → Prop) (c : X)
    (o : X → A) (R : X → X → K) : Tensor A X K → Prop
  | pay {F} (hp : ∀ w, P w (F w)) : SliceSpan P c o R F
  | row (x : X) (hx : x ≠ c) (g : Tensor A X K) (hg : Away (o x) g) :
      SliceSpan P c o R (fun w => R x (w (o x))*g w)
  | add {F G} : SliceSpan P c o R F → SliceSpan P c o R G →
      SliceSpan P c o R (fun w => F w + G w)
  | sub {F G} : SliceSpan P c o R F → SliceSpan P c o R G →
      SliceSpan P c o R (fun w => F w - G w)

abbrev Can (z : Int → K) (m : Int) (b : Budget A) (h : Nat) (c : X)
    (o : X → A) (R : X → X → K) := SliceSpan (Pay z m b h c) c o R

variable {w : A → X} {u v : K}

theorem payZero (hz : IntegerMap z) : Pay z m b h c w 0 :=
  ⟨⟨0, by rw [mulZ,hz.zero]⟩,fun _ => ⟨0,by rw [Int.mul_zero,hz.zero]⟩⟩

omit [Laws K] in
theorem payMulti (hz : IntegerMap z) (p : Multiple z (m^h) u) : Pay z m b h c w u := by
  refine ⟨?_,fun _ => p⟩
  obtain ⟨v,rfl⟩ := p
  exact ⟨_,(hz.mul ..).symm⟩

theorem Pay.add (hz : IntegerMap z) (p : Pay z m b h c w u) (q : Pay z m b h c w v) :
    Pay z m b h c w (u+v) := by
  obtain ⟨⟨x,hx⟩,sx⟩ := p
  obtain ⟨⟨y,hy⟩,sy⟩ := q
  refine ⟨⟨x+y,by rw [dist,hx,hy,hz.add]⟩,?_⟩
  intro h
  obtain ⟨a,rfl⟩ := sx h
  obtain ⟨d,rfl⟩ := sy h
  exact ⟨a+d,by rw [Int.mul_add,hz.add]⟩

theorem Pay.sub (hz : IntegerMap z) (p : Pay z m b h c w u) (q : Pay z m b h c w v) :
    Pay z m b h c w (u-v) := by
  obtain ⟨⟨x,hx⟩,sx⟩ := p
  obtain ⟨⟨y,hy⟩,sy⟩ := q
  refine ⟨⟨x-y,by rw [distS,hx,hy,hz.sub]⟩,?_⟩
  intro h
  obtain ⟨a,rfl⟩ := sx h
  obtain ⟨d,rfl⟩ := sy h
  exact ⟨a-d,by rw [Int.mul_sub,hz.sub]⟩

def Weave (o : X → A) (R : X → X → K) (g : X → Tensor A X K)
    (xs : List X) (w : A → X) := total (fun x => R x (w (o x))*g x w) xs

theorem uniqueSum (xs : List X) (nd : xs.Nodup) (p : X) (hp : p ∈ xs)
    (f : X → K) (zero : ∀ x, x ≠ p → f x = 0) : total f xs = f p := by
  have vanish (l : List X) (hl : p ∉ l) : total f l = 0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [total,zero a (by rintro rfl; exact hl (by simp)),ih (fun h => hl (by simp [h])),addZ]
  induction xs with
  | nil => simp at hp
  | cons a l ih =>
    obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
    by_cases eq : a = p
    · subst a; rw [total,vanish l na,addZ]
    · rw [total,zero a eq,addC,addZ]
      exact ih nl ((List.mem_cons.mp hp).resolve_left (Ne.symm eq))

/-- A single first factor occupies its own slot in either support model. -/
theorem Weave.row (o : X → A) (R : X → X → K) (labels : List X)
    (nd : (c::labels).Nodup) (all : ∀ x, x ∈ c::labels)
    (x : X) (hx : x ≠ c) (g : Tensor A X K) (hg : Away (o x) g) :
    ∃ q, (∀ t, Away (o t) (q t)) ∧ ∀ w, R x (w (o x))*g w - Weave o R q labels w = 0 := by
  let q := fun t w => if t = x then g w else 0
  refine ⟨q,?_,?_⟩
  · intro t y w agree
    dsimp [q]
    split
    · next eq => subst t; exact hg y w agree
    · rfl
  intro w
  have val : Weave o R q labels w = R x (w (o x))*g w := by
    unfold Weave
    rw [uniqueSum labels (List.nodup_cons.mp nd).2 x ((List.mem_cons.mp (all x)).resolve_left hx)
      _ (fun i hi => by simp only [q,if_neg hi,mulZ])]
    simp only [q,if_true]
  rw [val,subS]

/-- Subtract the second factors without introducing any new directions. -/
theorem Weave.diff (o : X → A) (R : X → X → K) (labels : List X)
    (f g : X → Tensor A X K) (u v : K) (w : A → X) :
    u - v - Weave o R (fun x y => f x y - g x y) labels w =
      (u - Weave o R f labels w) - (v - Weave o R g labels w) := by
  have minus (l : List X) :
      Weave o R (fun x y => f x y - g x y) l w = Weave o R f l w - Weave o R g l w := by
    unfold Weave
    induction l with
    | nil => exact (subS _).symm
    | cons a l ih => rw [total,total,total,distS,ih,cross]
  have comm (a b d e : K) : a-b-(d-e) = a-d-(b-e) := by
    have tri (r s t : K) : r-(s-t)=r+t-s := by
      simpa only [subAdd,subS,addZ] using (cross r t (s-t) t).symm
    have plus (r s t : K) : r-s+t = r+t-s := by
      simpa only [addZ,subZ] using (cross r t s 0).symm
    rw [tri,tri,plus,plus a d,subSwap]
  rw [minus,comm]

omit [Laws K] [Sub K] [OfNat K 1] in
theorem Weave.realizes (labels : List X) (R : X → X → K)
    {g : X → Tensor A X K} (away : ∀ u, Away (o u) (g u)) :
    Realizes (labels.map o) (Weave o R g labels) := by
  let p := fun u => (⟨o u,R u,g u,away u⟩ : Piece A X K)
  refine ⟨labels.map p,by rw [List.map_map]; rfl,?_⟩
  intro w
  change total (fun x => R x (w (o x))*g x w) labels =
        total (fun t : Piece A X K => t.value w) (labels.map p)
  induction labels with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,total,total,ih]
    rfl

theorem SliceSpan.collect {P : (A → X) → K → Prop}
    (zero : ∀ {w}, P w 0)
    (plus : ∀ {w u v}, P w u → P w v → P w (u+v))
    (minus : ∀ {w u v}, P w u → P w v → P w (u-v))
    (labels : List X) (nd : (c::labels).Nodup)
    (all : ∀ x, x ∈ c::labels) (work : SliceSpan P c o R T) :
    ∃ g, (∀ x, Away (o x) (g x)) ∧ ∀ w, P w (T w - Weave o R g labels w) := by
  induction work with
  | @pay F hp =>
    refine ⟨fun _ _ => 0, fun _ _ _ _ => rfl,?_⟩
    intro w
    simpa only [Weave,mulZ,total_zero,subZ] using hp w
  | row x hx g hg =>
    obtain ⟨q,away,eq⟩ := Weave.row o R labels nd all x hx g hg
    exact ⟨q,away,fun w => by rw [eq w]; exact zero⟩
  | @add F G _ _ ih ig =>
    obtain ⟨f,af,ef⟩ := ih
    obtain ⟨g,ag,eg⟩ := ig
    refine ⟨fun x w => f x w + g x w,fun x v u e => by dsimp only; rw [af _ _ _ e,ag _ _ _ e],?_⟩
    intro w
    simpa only [Weave,dist,total_add,cross] using plus (ef w) (eg w)
  | @sub F G _ _ ih ig =>
    obtain ⟨f,af,ef⟩ := ih
    obtain ⟨g,ag,eg⟩ := ig
    refine ⟨fun x w => f x w - g x w,fun x v u e => by dsimp only; rw [af _ _ _ e,ag _ _ _ e],?_⟩
    intro w
    rw [Weave.diff]
    exact minus (ef w) (eg w)

/-- Collect all terms associated to each label into a single slice. -/
theorem Can.weave (hz : IntegerMap z) (labels : List X) (nd : (c::labels).Nodup)
    (all : ∀ x, x ∈ c::labels) (work : Can z m b h c o R T) :
    ∃ g, (∀ x, Away (o x) (g x)) ∧ ∀ w, Pay z m b h c w (T w - Weave o R g labels w) :=
  work.collect (payZero hz) (Pay.add hz) (Pay.sub hz) labels nd all

noncomputable def atom (t : X) (w : A → X) : K := if ∀ i, w i = t then 1 else 0

theorem Can.sum (hz : IntegerMap z) (l : List X) (F : X → Tensor A X K)
    (hf : ∀ x, x ∈ l → Can z m b h c o R (F x)) :
    Can z m b h c o R (fun w => total (fun x => F x w) l) := by
  induction l with
  | nil => exact .pay fun _ => payZero hz
  | cons x l ih =>
    exact .add (hf x (by simp)) (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))

/-- Synthesize Z and G from the diagonal. Off the allowed cells, G absorbs
all errors. The list of axes retains its original order and multiplicity. -/
theorem finishBuild (hz : IntegerMap z) (labels : List X) (nd : (c::labels).Nodup)
    (all : ∀ x, x ∈ c::labels) (start : A)
    (work : ∀ x, Can z m b h c o R (atom x)) :
    ∃ Z G : Tensor A X K, Valid z m b h c Z G ∧ Realizes (labels.map o) Z := by
  let D : Tensor A X K := fun w => total (fun x => atom x w) (c::labels)
  have can : Can z m b h c o R D := Can.sum hz (c::labels) atom (fun x _ => work x)
  obtain ⟨g,away,err⟩ := can.weave hz labels nd all
  let Z := Weave o R g labels
  let G := fun w => if OpenCell c w then 0 else D w - Z w
  have eq (w) : D w = atom (w start) w := uniqueSum (c::labels) nd _ (all _) _ (by
    intro y ne
    exact if_neg fun bad => ne (bad start).symm)
  have good (w) : Z w + (D w - Z w) = D w := by rw [addC,subAdd]
  have grid (w) : ∃ k : Int, z (m ^ b (fun i => w i ≠ c)) * Z w = z k := by
    obtain ⟨q,eq'⟩ := (err w).1
    have u : ∃ a, D w = z a := by
      rw [eq,atom]
      split
      · exact ⟨1,hz.one.symm⟩
      · exact ⟨0,hz.zero.symm⟩
    obtain ⟨a,ha⟩ := u
    refine ⟨m ^ b (fun i => w i ≠ c) * a - q,?_⟩
    rw [hz.sub,hz.mul,← ha,← eq',← distS,subSub]
  refine ⟨Z,G,⟨grid,?_,?_,?_⟩,?_⟩
  · intro w; dsimp only [G]
    split
    · exact ⟨0,by rw [Int.mul_zero,hz.zero]⟩
    · exact (err w).2 ‹_›
  · intro x
    have no : ¬ OpenCell c (fun _ : A => x) := by rintro ⟨⟨_,_,ne⟩,_⟩; exact ne rfl
    rw [show G (fun _ => x) = _ from if_neg no,good,eq,atom]
    exact if_pos (fun _ => rfl)
  · intro w i j ne live
    apply Classical.byContradiction
    intro bad
    have no : ¬ OpenCell c w := fun hh => bad hh.2
    apply live
    rw [show G w = _ from if_neg no,good,eq,atom]
    exact if_neg fun same => ne ((same i).trans (same j).symm)
  · exact Weave.realizes labels R away

theorem SliceSpan.adjust {P : (A → X) → K → Prop} (ok : SliceSpan P c o R U)
    (err : ∀ w, P w (T w - U w)) : SliceSpan P c o R T := by
  simpa only [subAdd] using SliceSpan.add (.pay err) ok

def SpanRow (P : (A → X) → K → Prop) (c : X) (o : X → A) (R : X → X → K)
    (i : A) (v : X → K) : Prop :=
  ∀ g : Tensor A X K, Away i g → SliceSpan P c o R (fun w => v (w i)*g w)

variable {P : (A → X) → K → Prop}

omit [Laws K] [OfNat K 0] [OfNat K 1] in
theorem SpanRow.seed (x : X) (hx : x ≠ c) {i : A} (place : o x = i) :
    SpanRow P c o R i (R x) := by
  subst i; exact SliceSpan.row x hx

theorem SpanRow.scale {i : A} {v : X → K} (iv : SpanRow P c o R i v) (p : K) :
    SpanRow P c o R i (fun u => p * v u) := by
  intro g ag
  have step := iv (fun w => p * g w) (fun y u e => congrArg _ (ag _ _ e))
  simp only [mulA]
  simpa only [swap p] using step

theorem SpanRow.sub {i : A} {v w : X → K}
    (iv : SpanRow P c o R i v) (iw : SpanRow P c o R i w) :
    SpanRow P c o R i (fun u => v u - w u) := by
  intro g ag
  have f (x y d : K) : (x-y)*d=x*d-y*d := by rw [mulC,distS,mulC d x,mulC d]
  simp only [f]
  exact .sub (iv _ ag) (iw _ ag)

theorem Can.transport (ok : Can z m b h c o R U)
    (err : ∀ w, Pay z m b h c w (T w - U w)) : Can z m b h c o R T :=
  ok.adjust err

def Inside (z : Int → K) (m : Int) (b : Budget A) (h : Nat) (c : X)
    (o : X → A) (R : X → X → K) (i : A) (v : X → K) : Prop :=
  SpanRow (Pay z m b h c) c o R i v

omit [Laws K] [OfNat K 0] [OfNat K 1] in
theorem Inside.seed (x : X) (hx : x ≠ c) {i : A} (place : o x = i) :
    Inside z m b h c o R i (R x) :=
  SpanRow.seed x hx place

theorem Inside.scale {i : A} {v : X → K} (iv : Inside z m b h c o R i v) (p : K) :
    Inside z m b h c o R i (fun u => p * v u) :=
  SpanRow.scale iv p

theorem Inside.sub {i : A} {v w : X → K}
    (iv : Inside z m b h c o R i v) (iw : Inside z m b h c o R i w) :
    Inside z m b h c o R i (fun u => v u - w u) :=
  SpanRow.sub iv iw

theorem Inside.zero (hz : IntegerMap z) (i : A) :
    Inside z m b h c o R i (fun _ => 0) := by
  intro g _
  exact .pay (fun w => by rw [mulC,mulZ]; exact payZero hz)

end Layer
