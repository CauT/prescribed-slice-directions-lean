import SliceBase

/-!
A diagonal lower bound over an arbitrary field, with errors in a nonunital
subring not containing one.  No valuation extension theorem is assumed.
All field operations are parameters, so the proof needs Lean's Std only.
-/

namespace Diagonal
universe u v w

variable {K : Type u} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
open Laws

def Extends (E F : K → Prop) :=
  (∀ a, E a → F a) ∧ (∀ x, Safe E x → Safe F x)

omit [Add K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K] in
theorem Extends.refl (E : K → Prop) : Extends E E :=
  ⟨fun _ h => h, fun _ h => h⟩

omit [Add K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K] in
theorem Extends.trans {E F G : K → Prop} (h : Extends E F) (k : Extends F G) :
    Extends E G :=
  ⟨fun a e => k.1 a (h.1 a e), fun x e => k.2 x (h.2 x e)⟩

variable {E : K → Prop} {x y a b : K} {m n : Nat}

/-- Values of polynomials of degree at most n with coefficients in E. -/
def Span (E : K → Prop) (x : K) : Nat → K → Prop
  | 0, a => E a
  | n+1, a => ∃ c t, E c ∧ Span E x n t ∧ a = c + x * t

def Adjoin (E : K → Prop) (x a : K) := ∃ n, Span E x n a

theorem Span.const (e : Noise E) (ha : E a) : Span E x n a := by
  induction n generalizing a with
  | zero => exact ha
  | succ n ih => exact ⟨a, 0, ha, ih e.zero, by rw [mulZ, addZ]⟩

theorem Span.step (e : Noise E) (ha : Span E x n a) : Span E x (n+1) a := by
  induction n generalizing a with
  | zero => exact Span.const e ha
  | succ n ih =>
    obtain ⟨c,t,hc,ht,rfl⟩ := ha
    exact ⟨c,t,hc,ih ht,rfl⟩

theorem Span.up (e : Noise E) (ha : Span E x n a) (le : n ≤ m) : Span E x m a := by
  induction le with
  | refl => exact ha
  | step _ ih => exact Span.step e ih

theorem Span.sub (e : Noise E) (ha : Span E x n a) (hb : Span E x n b) :
    Span E x n (a-b) := by
  induction n generalizing a b with
  | zero => exact e.sub ha hb
  | succ n ih =>
    obtain ⟨c,t,hc,ht,rfl⟩ := ha
    obtain ⟨d,s,hd,hs,rfl⟩ := hb
    exact ⟨c-d,t-s,e.sub hc hd,ih ht hs,by rw [cross,distS]⟩

theorem Span.add (e : Noise E) (ha : Span E x n a) (hb : Span E x n b) :
    Span E x n (a+b) := by
  induction n generalizing a b with
  | zero => exact e.add ha hb
  | succ n ih =>
    obtain ⟨c,t,hc,ht,rfl⟩ := ha
    obtain ⟨d,s,hd,hs,rfl⟩ := hb
    refine ⟨c+d,t+s,e.add hc hd,ih ht hs,?_⟩
    rw [dist, addA, ← addA (x*t), addC (x*t) d, addA d, ← addA c d]

theorem Span.scale (hy : Safe E y) (ha : Span E x n a) :
    Span E x n (y*a) := by
  induction n generalizing a with
  | zero => exact hy _ ha
  | succ n ih =>
    obtain ⟨c,t,hc,ht,rfl⟩ := ha
    exact ⟨y*c,y*t,hy _ hc,ih ht,by rw [dist,swap y x]⟩

theorem Adjoin.ext (E : K → Prop) (x : K) : Extends E (Adjoin E x) := by
  refine ⟨fun a ha => ⟨0,ha⟩, ?_⟩
  rintro y hy a ⟨n,ha⟩
  exact ⟨n,Span.scale hy ha⟩

theorem Adjoin.byX (e : Noise E) : Safe (Adjoin E x) x := by
  rintro a ⟨n,ha⟩
  exact ⟨n+1,0,a,e.zero,ha,by rw [addC,addZ]⟩

theorem Adjoin.add (e : Noise E) (ha : Adjoin E x a) (hb : Adjoin E x b) :
    Adjoin E x (a+b) := by
  obtain ⟨m,ma⟩ := ha
  obtain ⟨n,nb⟩ := hb
  exact ⟨max m n, Span.add e (ma.up e (Nat.le_max_left ..)) (nb.up e (Nat.le_max_right ..))⟩

theorem Adjoin.closed (e : Noise E) (ok : ¬ Adjoin E x 1) : Noise (Adjoin E x) := by
  refine ⟨⟨0,e.zero⟩,ok,fun ha hb => Adjoin.add e ha hb,?_,?_⟩
  · rintro a b ⟨m,ma⟩ ⟨n,nb⟩
    exact ⟨max m n,Span.sub e (ma.up e (Nat.le_max_left ..)) (nb.up e (Nat.le_max_right ..))⟩
  · rintro a b ⟨m,ma⟩ hb
    induction m generalizing a with
    | zero => exact (Adjoin.ext E x).2 a (fun _ ht => e.mul ma ht) b hb
    | succ m ih =>
      obtain ⟨c,t,hc,ht,rfl⟩ := ma
      rw [mulC,dist,mulC b c,mulC b (x*t),mulA]
      exact Adjoin.add e ((Adjoin.ext E x).2 c (fun _ h => e.mul hc h) b hb)
        (Adjoin.byX e _ (ih ht))

/-- Iterated multiplication, avoiding any constraints on extraneous operations. -/
def shift (x : K) : Nat → K → K
  | 0, a => a
  | n+1, a => x * shift x n a

theorem shift_left (x a b : K) (n : Nat) :
    shift x n (a*b) = a * shift x n b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [shift,ih,swap x a]

theorem shift_add (x a b : K) (n : Nat) :
    shift x n (a+b) = shift x n a + shift x n b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [shift,ih,dist]

theorem Span.shifted (e : Noise E) (ha : E a) : Span E x n (shift x n a) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact ⟨0,_,e.zero,ih,by rw [addC (0 : K),addZ]; rfl⟩

theorem Span.splitTop (ha : Span E x (n+1) a) :
    ∃ b c, Span E x n b ∧ E c ∧ a = b + shift x (n+1) c := by
  induction n generalizing a with
  | zero =>
    obtain ⟨c,t,hc,ht,rfl⟩ := ha
    exact ⟨c,t,hc,ht,rfl⟩
  | succ n ih =>
    obtain ⟨c,t,hc,ht,rfl⟩ := ha
    obtain ⟨b,z,hb,hz,rfl⟩ := ih ht
    exact ⟨c+x*b,z,⟨c,b,hc,hb,rfl⟩,hz,by rw [dist,← addA]; rfl⟩

theorem Span.reverse (e : Noise E) (xy : x*y = 1) (ha : Span E y n a) :
    Span E x n (shift x n a) := by
  induction n generalizing a with
  | zero => exact ha
  | succ n ih =>
    obtain ⟨c,t,hc,ht,rfl⟩ := ha
    rw [shift_add]
    refine Span.add e (Span.shifted e hc) ?_
    rw [shift,shift_left,← mulA,xy,mulC 1,mulO]
    exact Span.step e (ih ht)

/-- Two opposite ratios cannot both be necessary to manufacture one.
    Remove the top coefficient of the longer relation. -/
theorem shorten (e : Noise E) (xy : x*y = 1)
    (a1 : Span E x (n+1) 1) (a2 : Span E y (n+1) 1) :
    Span E x n 1 := by
  obtain ⟨b,c,hb,hc,eq⟩ := Span.splitTop a1
  obtain ⟨f,t,hf,ht,eq'⟩ := a2
  have rel : (1 : K) - f = y*t := by
    calc
      (1 : K)-f = (f + y*t) - f := congrArg (fun z => z-f) eq'
      _ = y*t := by rw [addC,addSub]
  have sa : Safe E (1-f) := by
    intro z hz
    rw [mulC,distS,mulO,mulC z f]
    exact e.sub hz (e.mul hf hz)
  have sb := Span.scale sa hb
  have sc : Span E x n ((1-f) * shift x (n+1) c) := by
    rw [rel,← shift_left,mulC (y*t) c,shift,shift_left,swap x c,
      shift_left,← mulA x y,xy,mulC 1,mulO]
    exact Span.scale (fun _ h => e.mul hc h) (Span.reverse e xy ht)
  have h := Span.add e (Span.add e sb sc) (Span.const e hf)
  rw [← dist,← eq,mulO,subAdd] at h
  exact h

theorem opposite (e : Noise E) (xy : x*y = 1)
    (hx : Adjoin E x 1) (hy : Adjoin E y 1) : False := by
  have aux : ∀ m n, Span E x m 1 → Span E y n 1 → False := by
    intro m n
    induction m generalizing n with
    | zero => exact fun h _ => e.proper h
    | succ m im =>
      induction n with
      | zero => exact fun _ h => e.proper h
      | succ n j =>
        intro a b
        rcases Nat.le_total n m with le|le
        · exact im _ (shorten e xy a (b.up e (Nat.succ_le_succ le))) b
        · exact j a (shorten e ((mulC y x).trans xy) b (a.up e (Nat.succ_le_succ le)))
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact aux i j hi hj

theorem comparable (e : Noise E) (a b : K) :
    ∃ F, Noise F ∧ Extends E F ∧ ∃ c, Safe F c ∧ (b = c*a ∨ a = c*b) := by
  by_cases az : a = 0
  · exact ⟨E,e,.refl E,0,fun z _ => by rw [mulC,mulZ]; exact e.zero,
      .inr (by rw [az,mulC,mulZ])⟩
  obtain ⟨x,hx⟩ := divide a b az
  by_cases bad : Adjoin E x 1
  · have xn : x ≠ 0 := by
      intro xz
      subst x
      obtain ⟨i,hi⟩ := bad
      cases i with
      | zero => exact e.proper hi
      | succ n =>
        obtain ⟨c,t,hc,_,he⟩ := hi
        rw [mulC,mulZ,addZ] at he
        exact e.proper (he.symm ▸ hc)
    obtain ⟨y,hy⟩ := divide x 1 xn
    have xy := (mulC x y).trans hy.symm
    exact ⟨Adjoin E y,Adjoin.closed e (opposite e xy bad),Adjoin.ext ..,
      y,Adjoin.byX e,.inr (by rw [hx,← mulA,←hy,mulC,mulO])⟩
  · exact ⟨Adjoin E x,Adjoin.closed e bad,Adjoin.ext ..,x,Adjoin.byX e,.inl hx⟩


variable {X : Type v} {A : Type w}

/-- Compare finitely many coefficients, extending the noise set at each step. -/
theorem pivot (e : Noise E) (f : X → K) (l : List X) (hl : l ≠ []) :
    ∃ F, Noise F ∧ Extends E F ∧ ∃ p, p ∈ l ∧
      ∀ j, j ∈ l → ∃ c, Safe F c ∧ f j = c * f p := by
  induction l with
  | nil => exact False.elim (hl rfl)
  | cons a l ih =>
    by_cases h : l = []
    · subst l
      refine ⟨E,e,.refl _,a,by simp,?_⟩
      intro j hj
      have hj' : j = a := by simpa using hj
      subst j
      exact ⟨1,safeOne _,by rw [mulC,mulO]⟩
    obtain ⟨F,hf,ef,p,hp,old⟩ := ih h
    obtain ⟨G,hg,fg,c,hc,rel⟩ := comparable hf (f p) (f a)
    refine ⟨G,hg,ef.trans fg,?_⟩
    rcases rel with rel|rel
    · refine ⟨p,List.mem_cons_of_mem _ hp,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with eq|mem
      · subst j; exact ⟨c,hc,rel⟩
      · obtain ⟨b,hb,r⟩ := old _ mem
        exact ⟨b,fg.2 b hb,r⟩
    · refine ⟨a,by simp,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with eq|mem
      · subst j; exact ⟨1,safeOne _,by rw [mulC,mulO]⟩
      · obtain ⟨b,hb,r⟩ := old _ mem
        exact ⟨b*c,(fg.2 b hb).mul hc,by rw [r,rel,mulA]⟩

section Elimination
variable [DecidableEq A]

theorem subSwap (a b c : K) : a - b - c = a - c - b := by
  have h : a - b - c + (c+b) = a := by rw [← addA,subAdd,subAdd]
  have k : a - c - b + (c+b) = a := by rw [addC c b,← addA,subAdd,subAdd]
  calc
    _ = a - b - c + (c+b) - (c+b) := (addSub ..).symm
    _ = a - c - b + (c+b) - (c+b) := by rw [h,k]
    _ = _ := addSub ..

/-- Subtracting the pivot row kills the selected slice on the retained labels. -/
theorem cancelSlice (i : A) (p : X) (c f : X → K) (g T : (A → X) → K)
    (hg : Away i g) (x : A → X) (rel : f (x i) = c (x i) * f p) :
    shear i p c (fun y => f (y i)*g y + T y) x = shear i p c T x := by
  have gi : g (put x i p) = g x := hg _ _ (fun j ne => if_neg ne)
  have pi : put x i p i = p := if_pos rfl
  rw [shear,shear,dist,cross,pi,gi,rel,mulA,subS,addC,addZ]
end Elimination


/-- Local diagonal conditions on a list of labels, with no restrictions outside it. -/
structure Near (E : K → Prop) (l : List X) (T : (A → X) → K) : Prop where
  diag : ∀ a, a ∈ l → E (T (fun _ => a) - 1)
  off : ∀ x, (∀ i, x i ∈ l) → ∀ i j, x i ≠ x j → E (T x)

/-- No integrality condition is imposed on the individual slices. -/
theorem robust {s : Nat} {T : (A → X) → K} (ht : Uses s T)
    (axes : ∀ i : A, ∃ j, j ≠ i)
    (e : Noise E) (l : List X) (nd : l.Nodup) (near : Near E l T) :
    l.length ≤ s := by
  letI := Classical.typeDecidableEq A
  letI := Classical.typeDecidableEq X
  induction s generalizing T E l with
  | zero =>
    cases ht
    cases l with
    | nil => exact Nat.le_refl _
    | cons a l =>
      have h := e.sub e.zero (near.diag a (by simp))
      have eq : (0 : K) - (0 - 1) = 1 := by
        calc
          _ = ((0 : K) - 1 + 1) - (0 - 1) := by rw [subAdd]
          _ = _ := by rw [addC, addSub]
      rw [eq] at h
      exact False.elim (e.proper h)
  | succ s ih =>
    cases ht with
    | @cons s T i f g hg tail =>
      by_cases empty : l = []
      · simp [empty]
      obtain ⟨F,nf,ef,p,hp,coeff⟩ := pivot e f l empty
      have coeff' : ∀ a, ∃ c, a ∈ l → Safe F c ∧ f a = c * f p := by
        intro a
        by_cases ha : a ∈ l
        · obtain ⟨c,hc⟩ := coeff a ha
          exact ⟨c,fun _ => hc⟩
        · exact ⟨0,fun h => False.elim (ha h)⟩
      let c : X → K := fun a => Classical.choose (coeff' a)
      have hc (a : X) (ha : a ∈ l) : Safe F (c a) ∧ f a = c a * f p :=
        Classical.choose_spec (coeff' a) ha
      let U := fun x => f (x i)*g x + T x
      have removed (x : A → X) (mem : ∀ j, x j ∈ l.erase p) :
          F (c (x i) * U (put x i p)) := by
        apply (hc _ (List.mem_of_mem_erase (mem i))).1
        apply ef.1
        obtain ⟨j,hj⟩ := axes i
        apply near.off (put x i p) _ i j
        · intro eq
          have ep : p = x j := by simpa [put,hj] using eq
          exact nd.not_mem_erase (ep.symm ▸ mem j)
        · intro k
          by_cases hk : k = i
          · simpa [put,hk] using hp
          · simpa [put,hk] using (List.mem_of_mem_erase (mem k) : x k ∈ l)
      have next : Near F (l.erase p) (shear i p c T) := by
        constructor
        · intro a ha
          have mem : a ∈ l := List.mem_of_mem_erase ha
          rw [← cancelSlice i p c f g T hg (fun _ => a) (hc a mem).2,shear,subSwap]
          exact nf.sub (ef.1 _ (near.diag a mem)) (removed _ (fun _ => ha))
        · intro x mem j k ne
          have old := fun t => List.mem_of_mem_erase (mem t)
          rw [← cancelSlice i p c f g T hg x (hc _ (old i)).2,shear]
          exact nf.sub (ef.1 _ (near.off x old j k ne)) (removed x mem)
      have bound := ih (tail.shear i p c) nf (l.erase p) (nd.erase p) next
      rw [List.length_erase_of_mem hp] at bound
      omega

/-- The equality indicator, on any finite list of distinct labels. -/
theorem exactLower {s : Nat} {T : (A → X) → K}
    (ht : Uses s T) (axes : ∀ i : A, ∃ j, j ≠ i)
    (l : List X) (nd : l.Nodup)
    (diag : ∀ a, a ∈ l → T (fun _ => a) = 1)
    (off : ∀ x, (∀ i, x i ∈ l) → ∀ i j, x i ≠ x j → T x = 0) :
    l.length ≤ s := by
  apply robust ht axes (zeroNoise K) l nd
  exact ⟨fun a ha => by rw [diag a ha,subS], off⟩

/-- A square tensor with noise on every entry still has full slice rank. -/
theorem robustMinimum {T : (A → X) → K} (i : A) (axes : ∀ i : A, ∃ j, j ≠ i)
    (e : Noise E) (l : List X) (nd : l.Nodup) (all : ∀ a, a ∈ l)
    (near : Near E l T) : Minimum l.length T := by
  letI := Classical.typeDecidableEq X
  have u := rows T i l nd
  simp only [all,if_true] at u
  exact ⟨u,fun _ h => robust h axes e l nd near⟩

/-- Tao's diagonal lemma, including arbitrary nonzero diagonal weights on
a support list. Labels outside that list have zero diagonal coefficient. -/
theorem diagonalMinimum {T : (A → X) → K} (i : A) (axes : ∀ i : A, ∃ j, j ≠ i)
    (l : List X) (nd : l.Nodup)
    (support : ∀ a, T (fun _ => a) ≠ 0 ↔ a ∈ l)
    (off : ∀ x, ∀ i j, x i ≠ x j → T x = 0) : Minimum l.length T := by
  letI := Classical.typeDecidableEq X
  constructor
  · have eq : (fun x => if x i ∈ l then T x else 0) = T := by
      funext x
      by_cases small : x i ∈ l
      · exact if_pos small
      rw [if_neg small]
      by_cases z : T x = 0
      · exact z.symm
      have same : (fun _ : A => x i) = x := by
        funext j
        exact Classical.byContradiction (fun ne => z (off x i j ne))
      exact False.elim (small ((support _).mp (by rw [same]; exact z)))
    exact eq ▸ rows T i l nd
  · intro s hs
    have ex : ∀ a, ∃ c : K, a ∈ l → 1 = c * T (fun _ => a) := by
      intro a
      by_cases ha : a ∈ l
      · obtain ⟨c,hc⟩ := divide _ (1 : K) ((support a).mpr ha)
        exact ⟨c,fun _ => hc⟩
      · exact ⟨0,fun h => False.elim (ha h)⟩
    let u := fun a => Classical.choose (ex a)
    apply exactLower (hs.scale i u) axes l nd
    · intro a ha
      exact (Classical.choose_spec (ex a) ha).symm
    · intro x _ j k ne
      rw [off _ _ _ ne,mulZ]

/-- All moduli m ≥ 2, with arbitrary integral errors divisible by m.
    There is no bound or integrality requirement on any individual slice. -/
theorem modularMinimum {T : (A → X) → K} (i : A) (axes : ∀ i : A, ∃ j, j ≠ i)
    {z : Int → K} (hz : IntegerMap z) {m : Int} (hm : 2 ≤ m)
    (l : List X) (nd : l.Nodup) (all : ∀ a, a ∈ l)
    (diag : ∀ a, ∃ k : Int, T (fun _ => a) - 1 = z (m*k))
    (off : ∀ x, ∀ i j, x i ≠ x j → ∃ k : Int, T x = z (m*k)) :
    Minimum l.length T :=
  robustMinimum i axes (multipleNoise hz hm) l nd all
    ⟨fun a _ => diag a,fun x _ => off x⟩

/-- The exact integer energy of the small error, in grid units. -/
def energy (k : (A → X) → Int) (xs : List (A → X)) : Nat :=
  xs.foldr (fun x acc => (k x).natAbs ^ 2 + acc) 0

/-- A list of labels meeting every exceptional tuple suffices.  Different
tuples may be hit on different axes. -/
theorem hitBound {T : (A → X) → K} {s : Nat} (ht : Uses s T)
    (axes : ∀ i : A, ∃ j, j ≠ i) (e : Noise E)
    (l : List X) (nd : l.Nodup) (U : (A → X) → K) (near : Near E l U)
    (hits : List X)
    (hit : ∀ x, (∀ i, x i ∈ l) → T x ≠ U x → ∃ j, x j ∈ hits) :
    l.length ≤ s + hits.length := by
  letI := Classical.typeDecidableEq X
  induction hits generalizing l with
  | nil =>
    have eq (x) (mem : ∀ i, x i ∈ l) : T x = U x := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨j,bad⟩ := hit x mem ne
      exact List.not_mem_nil _ bad
    simp only [List.length_nil, Nat.add_zero]
    apply robust ht axes e l nd
    constructor
    · intro a ha
      rw [eq (fun _ => a) (fun _ => ha)]
      exact near.diag a ha
    · intro x mem i j ne
      rw [eq x mem]
      exact near.off x mem i j ne
  | cons a hits ih =>
    by_cases ha : a ∈ l
    · have nf : Near E (l.erase a) U :=
        ⟨fun b hb => near.diag b (List.mem_of_mem_erase hb),
         fun x mem => near.off x (fun i => List.mem_of_mem_erase (mem i))⟩
      have b := ih (l.erase a) (nd.erase a) nf (by
        intro x mem ne
        obtain ⟨j,hj⟩ := hit x (fun i => List.mem_of_mem_erase (mem i)) ne
        rcases List.mem_cons.mp hj with eq|yes
        · exact False.elim (nd.not_mem_erase (eq ▸ mem j))
        · exact ⟨j,yes⟩)
      rw [List.length_erase_of_mem ha] at b
      rw [List.length_cons]
      omega
    · have b := ih l nd near (by
        intro x mem ne
        obtain ⟨j,hj⟩ := hit x mem ne
        rcases List.mem_cons.mp hj with eq|yes
        · exact False.elim (ha (eq ▸ mem j))
        · exact ⟨j,yes⟩)
      rw [List.length_cons]
      omega

/-- Pick one coordinate per nonzero error, allowing coordinate choices
to vary with the tuple. -/
def hitsOf (k : (A → X) → Int) (axis : (A → X) → A) (xs : List (A → X)) :=
  (xs.filter (fun x => k x != 0)).map (fun x => x (axis x))

theorem hits_le_energy (k : (A → X) → Int) (axis : (A → X) → A) (xs : List (A → X)) :
    (hitsOf k axis xs).length ≤ energy k xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases hx : k x = 0
    · simpa [hitsOf,energy,hx] using ih
    · have pos : 0 < (k x).natAbs ^ 2 := Nat.pow_pos (by omega)
      simp [hitsOf,energy,hx]
      simp [hitsOf,energy] at ih
      omega

/-- Two-error lower bound with no analytic theorem as an assumption.
    With c = 2^(-b) and m = 2^h, the conclusion is
    n ≤ s + 4^b ||L||_F^2, where L(x) = c * z(k(x)). -/
theorem gridLower {T : (A → X) → K} {s : Nat} (ht : Uses s T)
    (i : A) (axes : ∀ i : A, ∃ j, j ≠ i)
    {z : Int → K} (hz : IntegerMap z) {m : Int} (hm : 2 ≤ m)
    (l : List X) (nd : l.Nodup) (c : K) (k : (A → X) → Int)
    (xs : List (A → X)) (cover : ∀ x, (∀ j, x j ∈ l) → k x ≠ 0 → x ∈ xs)
    (near : Near (Multiple z m) l (fun x => T x + c * z (k x))) :
    l.length ≤ s + energy k xs := by
  let axis : (A → X) → A := fun _ => i
  apply Nat.le_trans _ (Nat.add_le_add_left (hits_le_energy k axis xs) s)
  apply hitBound ht axes (multipleNoise hz hm) l nd _ near
  intro x mem ne
  have nz : k x ≠ 0 := by
    intro h
    apply ne
    rw [h,hz.zero,mulZ,addZ]
  refine ⟨i,List.mem_map.mpr ⟨x,?_,rfl⟩⟩
  exact List.mem_filter.mpr ⟨cover x mem nz, by simp [nz]⟩

/- Concrete check of the field interface on the two-element field.
    This section adds no assumptions to any of the proofs. -/
section BinaryExample
local instance : Add Bool := ⟨Bool.xor⟩
local instance : Sub Bool := ⟨Bool.xor⟩
local instance : Mul Bool := ⟨Bool.and⟩
local instance : OfNat Bool 0 := ⟨false⟩
local instance : OfNat Bool 1 := ⟨true⟩

theorem binaryLaws : Laws Bool := by
  constructor <;> decide

end BinaryExample

#print axioms Diagonal.gridLower
#print axioms Diagonal.hitBound

#print axioms Diagonal.opposite
#print axioms Diagonal.robustMinimum
#print axioms Diagonal.diagonalMinimum
#print axioms Diagonal.modularMinimum
end Diagonal
