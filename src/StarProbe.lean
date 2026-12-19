import StarPair
import StarSpec

/-! A diagonal summand of a contracted tensor is small if every
other summand is small. The divisor may change between tests. -/
namespace Star
open Diagonal Diagonal.Laws Bands
open scoped Classical
variable {A X K : Type}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {E F : K → Prop} {q d a b : K} {T : Tensor A X K} {c : X}
variable {bs : List (Piece A X K)} {l : List X}

def Tiny (E : K → Prop) (d a : K) : Prop := ∃ u, E u ∧ a = d*u

theorem tinyZero (e : Noise E) (d : K) : Tiny E d 0 :=
  ⟨0,e.zero,(mulZ _).symm⟩

theorem tinyOne : Tiny E 1 a ↔ E a := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    rwa [mulC,mulO]
  · exact fun h => ⟨a,h,by rw [mulC,mulO]⟩

omit [Add K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K] in
theorem Tiny.extend (h : Tiny E d a) (ef : Extends E F) : Tiny F d a := by
  obtain ⟨v,hv,eq⟩ := h
  exact ⟨v,ef.1 _ hv,eq⟩

theorem Tiny.add (e : Noise E) (ha : Tiny E d a) (hb : Tiny E d b) :
    Tiny E d (a+b) := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  exact ⟨_,e.add hx hy,(dist ..).symm⟩

theorem Tiny.sub (e : Noise E) (ha : Tiny E d a) (hb : Tiny E d b) :
    Tiny E d (a-b) := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  exact ⟨_,e.sub hx hy,(distS ..).symm⟩

theorem Tiny.scale (ha : Tiny E d a) (sb : Safe E b) : Tiny E d (a*b) := by
  obtain ⟨v,hv,rfl⟩ := ha
  exact ⟨_, sb _ hv,by rw [mulA,mulC v b]⟩

theorem Tiny.drop (ha : Tiny E (d*q) a) (sq : Safe E q) : Tiny E d a := by
  obtain ⟨v,hv,rfl⟩ := ha
  exact ⟨_,sq _ hv,mulA ..⟩

theorem Tiny.grid (ha : Tiny E (d*q) a) (sb : Safe E (q*b)) : Tiny E d (b*a) := by
  obtain ⟨v,hv,rfl⟩ := ha
  exact ⟨_,sb _ hv,by rw [mulA d,swap b d,mulC q b,mulA b]⟩

theorem safeZero (e : Noise E) : Safe E 0 := fun t _ => by rw [mulC,mulZ]; exact e.zero

theorem prodTiny (al : List A) (nd : al.Nodup) (all : ∀ i, i ∈ al)
    (v : A → K) (sv : ∀ i, Safe E (v i)) (i : A) (ti : Tiny E d (v i)) :
    Tiny E d (prod v al) := by
  obtain ⟨m,_,_,split⟩ := isolate al nd i (all i) (K:=K)
  rw [split]
  exact ti.scale (safeProd v m sv)

theorem prodUnit (al : List A) (v : A → K) (unit : ∀ i, i ∈ al → v i = 1) :
    prod v al = 1 := by
  induction al with
  | nil => rfl
  | cons i al ih =>
    rw [prod,unit i (by simp),ih (fun j h => unit j (List.mem_cons_of_mem _ h)),mulO]

theorem prodSingle (al : List A) (nd : al.Nodup) (all : ∀ i, i ∈ al)
    (v : A → K) (i : A) (unit : ∀ j, j ≠ i → v j = 1) : prod v al = v i := by
  obtain ⟨m,_,mem,split⟩ := isolate al nd i (all i) (K:=K)
  rw [split,prodUnit m v (fun j h => unit j ((mem j).mp h).2),mulO]

theorem subSub (x y : K) : x - (x-y) = y := by
  calc
    _ = (x-y+y)-(x-y) := by rw [subAdd]
    _ = y := by rw [addC,addSub]

/-- Delete one summand before choosing the ideal that bounds the rest. -/
theorem totalExcept {P : Type} (D : K → Prop) (zero : D 0)
    (add : ∀ {x y}, D x → D y → D (x+y)) (f : P → K) (xs : List P) (t : P)
    (nd : xs.Nodup) (ht : t ∈ xs) (rest : ∀ p, p ≠ t → D (f p)) :
    D (total f xs - f t) := by
  have all (l : List P) (miss : t ∉ l) : D (total f l) := by
    induction l with
    | nil => exact zero
    | cons p l ih =>
      exact add (rest p (fun eq => miss (by simp [eq])))
        (ih (fun h => miss (List.mem_cons_of_mem _ h)))
  induction xs with
  | nil => simp at ht
  | cons x xs ih =>
    obtain ⟨no,nd'⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ht with rfl|hl
    · rw [total,addC,addSub]
      exact all _ no
    · have eq : total f (x::xs) - f t = f x + (total f xs - f t) := by
        rw [total,← addSub (f x + (total f xs - f t)) (f t),addA,subAdd]
      rw [eq]
      exact add (rest _ (fun eq => no (eq.symm ▸ hl))) (ih nd' hl)

theorem tinyTotal {P : Type} (e : Noise E) (f : P → K) (xs : List P) (t : P)
    (nd : xs.Nodup) (ht : t ∈ xs) (rest : ∀ p, p ≠ t → Tiny E d (f p)) :
    Tiny E d (total f xs - f t) :=
  totalExcept _ (tinyZero e _) (Tiny.add e) f xs t nd ht rest

/-- Divisibility information needed by one projection. The initial
coverage argument uses d=1, independently of the denominator q. -/
structure Profile (E : K → Prop) (q d : K) (c : X) (T : Tensor A X K) : Prop where
  e : Noise E
  grid : ∀ y, Safe E (q * T y)
  diag : ∀ t, Tiny E d (T (fun _ => t) - 1)
  off : ∀ y, ∀ i j, y i ≠ y j → ¬ Allowed c y → Tiny E d (T y)

omit [Laws K] in
theorem Profile.extend (h : Profile E q d c T) (f : Noise F) (ef : Extends E F) :
    Profile F q d c T :=
  ⟨f,fun y => ef.2 _ (h.grid y),fun t => (h.diag t).extend ef,
   fun y i j diff no => (h.off y i j diff no).extend ef⟩

variable {r : K}

/-- q is the denominator, r the additional cost of a single-star entry.
For a single ordinary label that cost can be dropped. -/
structure Control (E : K → Prop) (q r : K) (c : X) (T : Tensor A X K)
    extends Profile E q (q*r) c T : Prop where
  sq : Safe E q
  sr : Safe E r
  single : r = q ∨ (∀ x y, x ≠ c → y ≠ c → x = y)

omit [Laws K] in
theorem Control.extend (h : Control E q r c T) (f : Noise F) (ef : Extends E F) :
    Control F q r c T :=
  ⟨h.toProfile.extend f ef,ef.2 _ h.sq,ef.2 _ h.sr,h.single⟩

theorem Control.ordinary (h : Control E q r c T) : Profile E q 1 c T := by
  have drop (x) (hx : Tiny E (q*r) x) : Tiny E 1 x := by
    obtain ⟨v,hv,rfl⟩ := hx
    exact tinyOne.mpr ((h.sq.mul h.sr) _ hv)
  exact ⟨h.e,h.grid,fun t => drop _ (h.diag t),fun y i j ne no => drop _ (h.off y i j ne no)⟩

structure Sheet (bs : List (Piece A X K)) (T : Tensor A X K) (l : List X) (c : X)
    (al : List A) : Prop where
  rep : Represents bs T
  nd : al.Nodup
  all : ∀ i, i ∈ al
  xn : (c :: l).Nodup
  xa : ∀ j, j ∈ c :: l
  axes : ∀ i j : A, ∃ k, k ≠ i ∧ k ≠ j
  first : Nonempty A

variable {al : List A}

/-- The same cancellation works for every additive subgroup, including
a power of m times the valuation ring and its maximal ideal. -/
theorem contractionTest (sheet : Sheet bs T l c al) (w : A → X → K)
    (kill : ∀ i, Perp (c::l) (factors bs i) (w i)) (t : A → X) (D : K → Prop)
    (zero : D 0) (add : ∀ {x y}, D x → D y → D (x+y)) (sub : ∀ {x y}, D x → D y → D (x-y))
    (rest : ∀ y, y ≠ t → D (T y * prod (fun i => w i (y i)) al)) :
    D (T t * prod (fun i => w i (t i)) al) := by
  obtain ⟨ys,ny,ay⟩ := Tabulate.arrow ⟨al,sheet.nd,sheet.all⟩ ⟨c::l,sheet.xn,sheet.xa⟩
  have sum := vanishes sheet.rep al sheet.nd sheet.all (c::l) sheet.xn sheet.xa ys ny ay w kill
  let f := fun y : A → X => T y * prod (fun i => w i (y i)) al
  have except := totalExcept D zero add f ys t ny (ay t) rest
  rw [show total f ys = 0 from sum] at except
  simpa only [subSub] using sub zero except

/-- The same coordinate test at scales 1, q*r and q. -/
theorem probe {d₀ : K} (s : Sheet bs T l c al) (h : Profile E q d₀ c T)
    (weaken : ∀ a, Tiny E d₀ a → Tiny E d a)
    (w : A → X → K) (kill : ∀ i, Perp (c::l) (factors bs i) (w i))
    (safe : ∀ i x, Safe E (w i x)) (t : X)
    (others : ∀ x, x ≠ t → ∃ i, Tiny E d (w i x))
    (invalid : ∀ y, ∀ i j, y i ≠ y j → Allowed c y → ∃ i, Tiny E (d*q) (w i (y i))) :
    Tiny E d (prod (fun i => w i t) al) := by
  have live := contractionTest s w kill (fun _ => t) _ (tinyZero h.e d) (Tiny.add h.e) (Tiny.sub h.e) (by
    intro y ne
    obtain ⟨a⟩ := s.first
    by_cases same : ∀ i, y i = y a
    · have diff : y a ≠ t := fun eq => ne (funext fun i => (same i).trans eq)
      obtain ⟨i,hi⟩ := others _ diff
      have eq : y = fun _ => y a := funext same
      let v := fun i => w i (y a)
      have e := (weaken _ (h.diag (y a))).scale (safeProd v al (fun j => safe j _))
      have small := prodTiny al s.nd s.all v (fun j => safe j _) i hi
      have z := Tiny.add h.e e small
      rw [eq]
      rw [mulC,distS,mulO,subAdd,mulC] at z
      exact z
    · obtain ⟨i,diff⟩ := Classical.not_forall.mp same
      by_cases allow : Allowed c y
      · obtain ⟨j,hj⟩ := invalid y i a diff allow
        exact (prodTiny al s.nd s.all (fun k => w k (y k))
          (fun k => safe k _) j hj).grid (h.grid y)
      · exact (weaken _ (h.off _ i a diff allow)).scale
          (safeProd _ _ (fun k => safe k (y k))))
  have err := (weaken _ (h.diag t)).scale (safeProd (fun i => w i t) al (fun i => safe i t))
  rw [mulC,distS,mulO,mulC] at err
  have final := Tiny.sub h.e live err
  rwa [subSub] at final

end Star
