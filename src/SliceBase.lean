import Std

/-! Common scalar laws, the slice relation and its elementary functoriality.
There is no slice lower bound in this module. -/

namespace Diagonal
universe u v w

/-- Scalar laws used below. Only existing operations are constrained. -/
class Laws (K : Type u) [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] : Prop where
  ne : (1 : K) ≠ 0
  addC (a b : K) : a + b = b + a
  addA (a b c : K) : (a + b) + c = a + (b + c)
  addZ (a : K) : a + 0 = a
  subZ (a : K) : a - 0 = a
  subS (a : K) : a - a = 0
  subAdd (a b : K) : a - b + b = a
  addSub (a b : K) : a + b - b = a
  cross (a b c d : K) : (a + b) - (c + d) = (a - c) + (b - d)
  mulC (a b : K) : a * b = b * a
  mulA (a b c : K) : a * b * c = a * (b * c)
  mulO (a : K) : a * 1 = a
  mulZ (a : K) : a * 0 = 0
  dist (a b c : K) : a * (b + c) = a * b + a * c
  distS (a b c : K) : a * (b - c) = a * b - a * c
  divide (a b : K) : a ≠ 0 → ∃ c : K, b = c * a

variable {K : Type u} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
open Laws

theorem swap (x y z : K) : x * (y * z) = y * (x * z) := by
  rw [← mulA, mulC x y, mulA]

/-- The noise coefficients form an additive subgroup closed under products. -/
structure Noise (E : K → Prop) : Prop where
  zero : E 0
  proper : ¬ E 1
  add : ∀ {a b}, E a → E b → E (a + b)
  sub : ∀ {a b}, E a → E b → E (a - b)
  mul : ∀ {a b}, E a → E b → E (a * b)

def Safe (E : K → Prop) (x : K) := ∀ a, E a → E (x * a)

variable {E : K → Prop} {x y a b : K} {m n : Nat}

theorem Safe.mul (hx : Safe E x) (hy : Safe E y) : Safe E (x * y) :=
  fun z hz => by rw [mulA]; exact hx _ (hy z hz)

variable {X : Type v} {A : Type w}

theorem safeOne (E : K → Prop) : Safe E 1 :=
  fun a ha => by rw [mulC,mulO]; exact ha

/-- The factor of a slice that does not depend on the separated coordinate. -/
def Away (i : A) (g : (A → X) → K) : Prop :=
  ∀ x y, (∀ j, j ≠ i → x j = y j) → g x = g y

/-- A sum of exactly s slices, each choosing its own singleton axis. -/
inductive Uses : Nat → ((A → X) → K) → Prop where
  | nil : Uses 0 (fun _ => 0)
  | cons {s T} (i : A) (f : X → K) (g : (A → X) → K)
      (hg : Away i g) (ht : Uses s T) :
      Uses (s+1) (fun x => f (x i) * g x + T x)

section Elimination
variable [DecidableEq A]

def put (x : A → X) (i : A) (p : X) (j : A) : X :=
  if j = i then p else x j

def shear (i : A) (p : X) (c : X → K) (T : (A → X) → K) (x : A → X) :=
  T x - c (x i) * T (put x i p)

/-- A row operation along any single axis sends a slice to a slice. -/
theorem Uses.shear {s : Nat} {T : (A → X) → K} (ht : Uses s T)
    (i : A) (p : X) (c : X → K) : Uses s (Diagonal.shear i p c T) := by
  induction ht with
  | nil =>
    have h : Diagonal.shear i p c (fun _ => 0) = fun _ => 0 := by
      funext x
      rw [Diagonal.shear,mulZ,subS]
    rw [h]
    exact .nil
  | @cons s T j f g hg _ ih =>
    by_cases eq : j = i
    · subst j
      let f' := fun a => f a - c a * f p
      have h : Diagonal.shear i p c (fun x => f (x i)*g x + T x) =
          fun x => f' (x i) * g x + Diagonal.shear i p c T x := by
        funext x
        have gi : g (put x i p) = g x := hg _ _ (fun k ne => if_neg ne)
        have atp : put x i p i = p := if_pos rfl
        simp only [Diagonal.shear, dist, cross, atp, gi, f']
        rw [mulC (_ - _) (g x),distS,mulC (g x) (f _),mulC (g x),mulA]
      rw [h]
      exact .cons i f' g hg ih
    · have away : Away j (Diagonal.shear i p c g) := by
        intro x y rel
        have eqp : g (put x i p) = g (put y i p) := by
          apply hg
          intro k ne
          simp only [put,rel k ne]
        rw [Diagonal.shear,Diagonal.shear,hg x y rel,eqp,rel i (Ne.symm eq)]
      have h : Diagonal.shear i p c (fun x => f (x j)*g x + T x) =
          fun x => f (x j) * Diagonal.shear i p c g x + Diagonal.shear i p c T x := by
        funext x
        have atj : put x i p j = x j := if_neg eq
        simp only [Diagonal.shear,dist,cross,atj,distS]
        rw [swap (c _) (f _)]
      rw [h]
      exact .cons j f _ away ih

end Elimination

theorem zeroNoise (K : Type u) [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K] :
    Noise (fun a : K => a = 0) := by
  refine ⟨rfl,ne,?_,?_,?_⟩
  · intro a b ha hb
    rw [ha,hb,addZ]
  · intro a b ha hb
    rw [ha,hb,subS]
  · intro a b _ hb
    rw [hb,mulZ]

/-- Multiplying any one axis by a function preserves the slice count. -/
theorem Uses.scale {s : Nat} {T : (A → X) → K} (h : Uses s T) (i : A) (u : X → K) :
    Uses s (fun x => u (x i) * T x) := by
  induction h with
  | nil =>
    simp only [mulZ]
    exact .nil
  | @cons s T j f g hg _ ih =>
    simp only [dist]
    by_cases eq : i = j
    · subst j
      simp only [← mulA]
      exact .cons i (fun a => u a * f a) g hg ih
    · have gh : Away j (fun x => u (x i) * g x) := by
        intro x y rel
        change u (x i) * g x = u (y i) * g y
        rw [rel i eq,hg x y rel]
      simp only [swap (u _) (f _)]
      exact .cons j f _ gh ih

/-- Restrict the tensor to rows on a list, then expand one row at a time. -/
theorem rows [DecidableEq X] (T : (A → X) → K) (i : A) (l : List X) (nd : l.Nodup) :
    Uses l.length (fun x => if x i ∈ l then T x else 0) := by
  letI := Classical.typeDecidableEq A
  induction l with
  | nil =>
    simp only [List.not_mem_nil, if_false, List.length_nil]
    exact .nil
  | cons a l ih =>
    have nd' := List.nodup_cons.mp nd
    let g := fun x : A → X => T (put x i a)
    let f := fun b : X => if b = a then (1 : K) else 0
    have hg : Away i g := by
      intro x y rel
      apply congrArg T
      funext j
      by_cases eq : j = i
      · simp [put,eq]
      · simp [put,eq,rel _ eq]
    have eq : (fun x => if x i ∈ a::l then T x else 0) =
        (fun x => f (x i)*g x + (if x i ∈ l then T x else 0)) := by
      funext x
      by_cases xa : x i = a
      · have same : put x i a = x := by
          funext j
          by_cases eq : j = i
          · simp [put,eq,xa]
          · exact if_neg eq
        simp [g,f,xa,nd'.1,same,mulC (1 : K),mulO,addZ]
      · simp [f,xa,mulC (0 : K),mulZ,addC (0 : K),addZ]
    rw [eq]
    exact .cons i f g hg (ih nd'.2)

/-- A minimum slice count, with no choice of a preferred decomposition. -/
def Minimum (n : Nat) (T : (A → X) → K) :=
  Uses n T ∧ ∀ s, Uses s T → n ≤ s

/-- An explicit copy of the integers in the coefficient field. -/
structure IntegerMap (z : Int → K) : Prop where
  zero : z 0 = 0
  one : z 1 = 1
  add : ∀ a b, z (a+b) = z a + z b
  sub : ∀ a b, z (a-b) = z a - z b
  mul : ∀ a b, z (a*b) = z a * z b
  inj : ∀ a b, z a = z b → a = b

def Multiple (z : Int → K) (m : Int) (x : K) := ∃ k : Int, x = z (m*k)

omit [Laws K] in
theorem multipleNoise {z : Int → K} (hz : IntegerMap z) {m : Int} (hm : 2 ≤ m) :
    Noise (Multiple z m) := by
  constructor
  · exact ⟨0,by rw [Int.mul_zero,hz.zero]⟩
  · rintro ⟨k,hk⟩
    have h := hz.inj 1 (m*k) (hz.one.trans hk)
    by_cases n : 0 < k
    · have bad := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ k by omega)
        (show 0 ≤ m by omega)
      rw [Int.mul_one] at bad
      omega
    · have bad := Int.mul_le_mul_of_nonneg_left (show k ≤ 0 by omega) (show 0 ≤ m by omega)
      rw [Int.mul_zero] at bad
      omega
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,by rw [Int.mul_add,hz.add]⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a-b,by rw [Int.mul_sub,hz.sub]⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a*(m*b),by rw [← hz.mul,Int.mul_assoc]⟩

omit [Laws K] in
theorem safeInt {z : Int → K} (hz : IntegerMap z) (p a : Int) : Safe (Multiple z p) (z a) := by
  rintro _ ⟨k,rfl⟩
  refine ⟨a*k,?_⟩
  rw [← hz.mul,← Int.mul_assoc,Int.mul_comm a p,Int.mul_assoc]

theorem safeSub (e : Noise E) (hx : Safe E x) (hy : Safe E y) : Safe E (x-y) := by
  intro t ht
  rw [mulC,distS,mulC t x,mulC t y]
  exact e.sub (hx _ ht) (hy _ ht)

end Diagonal
