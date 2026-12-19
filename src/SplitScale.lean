import StarStrict
import SplitSpec

/-! Signed lower bounds on the exponent of m. Safe E is the ring of
multipliers preserving E. We never need that E be a principal ideal:
the full power of m is carried separately from the safe multiplier. -/
namespace Star
open Diagonal Diagonal.Laws Bands
open scoped Classical
variable {A X K : Type}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]

structure Scale (K : Type) [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] where
  z : Int → K
  m : Int
  hz : IntegerMap z
  hm : 2 ≤ m
  E : K → Prop
  e : Noise E
  ext : Extends (Multiple z m) E

variable {s : Scale K} {i j k : Int} {x y : K}

def Scale.pow (s : Scale K) (n : Nat) := s.z (s.m^n)

def Level (s : Scale K) (j : Int) (x : K) : Prop :=
  ∃ p q : Nat, j = (p:Int)-q ∧ ∃ u, Safe s.E u ∧ s.pow q * x = s.pow p * u

omit [Laws K] in
theorem Scale.int (s : Scale K) (n : Int) : Safe s.E (s.z n) :=
  s.ext.2 _ (safeInt s.hz _ _)

omit [Laws K] in
theorem Scale.powZero (s : Scale K) : s.pow 0 = 1 := by
  rw [Scale.pow,Int.pow_zero,s.hz.one]

omit [Laws K] in
theorem Scale.plus (s : Scale K) (p q : Nat) : s.pow (p+q) = s.pow p * s.pow q := by
  rw [Scale.pow,intPowerAdd,s.hz.mul]; rfl

omit [Laws K] in
theorem Scale.safe (s : Scale K) (hx : Safe s.E x) : Level s 0 x :=
  ⟨0,0,rfl,x,hx,rfl⟩

theorem Scale.zero (s : Scale K) (j : Int) : Level s j 0 :=
  ⟨j.toNat,(-j).toNat,(Int.toNat_sub_toNat_neg _).symm,0,safeZero s.e,by rw [mulZ,mulZ]⟩

theorem Scale.one (s : Scale K) : Level s 0 1 := s.safe (safeOne _)

theorem Level.down (hx : Level s i x) (le : j ≤ i) : Level s j x := by
  obtain ⟨p,q,rfl,u,hu,eq⟩ := hx
  let n := ((p:Int)-q-j).toNat
  refine ⟨p,n+q,by have hn : (n:Int) = (p:Int)-q-j := Int.toNat_of_nonneg (by omega); omega,_,(s.int (s.m^n)).mul hu,?_⟩
  change _ = s.pow p * (s.pow n * u)
  rw [s.plus,mulA,eq,swap]

theorem Level.asRatio (hx : Level s i x) (a b : Nat) (eq : i = (a:Int)-b) :
    ∃ u, Safe s.E u ∧ s.pow b * x = s.pow a * u := by
  obtain ⟨p,q,ep,u,hu,h⟩ := hx
  have e : s.pow q * (s.pow b * x) = s.pow q * (s.pow a * u) := by
    rw [swap,h,← mulA,← s.plus,show b+p=q+a by omega,s.plus,mulA]
  obtain ⟨t,ht⟩ := divide (s.pow q) 1 (arPower s.hz s.hm q)
  refine ⟨u,hu,?_⟩
  have f := congrArg (fun v => t*v) e
  dsimp only at f
  rwa [← mulA t (s.pow q),← mulA t (s.pow q),← ht,mulC 1,mulO,mulC 1,mulO] at f

theorem Level.mul (hx : Level s i x) (hy : Level s j y) : Level s (i+j) (x*y) := by
  obtain ⟨p,q,ep,u,hu,h⟩ := hx
  obtain ⟨a,b,ea,v,hv,g⟩ := hy
  refine ⟨p+a,q+b,by omega,u*v,hu.mul hv,?_⟩
  have mid (x y z t : K) : x*y*(z*t) = x*z*(y*t) := by rw [mulA,swap y,← mulA]
  rw [s.plus,s.plus,mid,h,g,mid]

theorem Level.times (hx : Level s i x) (hy : Level s 0 y) : Level s i (x*y) := by
  simpa using hx.mul hy

theorem Level.left (hx : Level s i x) (hy : Level s 0 y) : Level s i (y*x) := by
  rw [mulC]; exact hx.times hy

theorem Level.sub (hx : Level s i x) (hy : Level s i y) : Level s i (x-y) := by
  have eq : i = (i.toNat:Int)-(-i).toNat := (Int.toNat_sub_toNat_neg _).symm
  obtain ⟨u,hu,h⟩ := hx.asRatio _ _ eq
  obtain ⟨v,hv,g⟩ := hy.asRatio _ _ eq
  exact ⟨_,_,eq,u-v,safeSub s.e hu hv,by rw [distS,h,g,distS]⟩

theorem Level.add (hx : Level s i x) (hy : Level s i y) : Level s i (x+y) := by
  have w := hx.sub ((s.zero i).sub hy)
  have eq : x - (0-y) = x+y := by
    rw [← addSub (x+y) (0-y),addA,addC y,subAdd,addZ]
  rwa [eq] at w

theorem Level.proper (hx : Level s i 1) (pos : 0 < i) : False := by
  obtain ⟨u,hu,eq⟩ := (hx.down (show 1 ≤ i by omega)).asRatio 1 0 rfl
  rw [s.powZero,mulO,Scale.pow,Int.pow_succ,Int.pow_zero,Int.one_mul,mulC] at eq
  have m : s.E (s.z s.m) := s.ext.1 _ ⟨1,by rw [Int.mul_one]⟩
  exact s.e.proper (eq.symm ▸ hu _ m)

theorem Scale.multiply (s : Scale K) (p : Nat) (hx : Multiple s.z (s.m^p) x) :
    Level s p x := by
  obtain ⟨t,ht⟩ := hx
  exact ⟨p,0,by simp,s.z t,s.int _,by rw [s.powZero,mulC 1,mulO,ht,s.hz.mul]; rfl⟩

theorem Scale.denom (s : Scale K) (p : Nat) (hx : ∃ t, s.pow p * x = s.z t) :
    Level s (-(p:Int)) x := by
  obtain ⟨t,ht⟩ := hx
  exact ⟨0,p,by simp,s.z t,s.int _,by rw [s.powZero,mulC 1,mulO,ht]⟩

end Star
