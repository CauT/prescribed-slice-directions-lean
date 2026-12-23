import JointSpec

/-! Congruences with an explicit power of the modulus. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {s : Scale K} {h : Nat} {c : Fin 4} {Z G : JTensor K} {a : Fin 3 → Nat}

variable {x y u v : K}

def JMod (s : Scale K) (h : Nat) (x y : K) := Level s h (x-y)

theorem jpow (s : Scale K) (h : Nat) : Level s h (s.pow h) :=
  s.multiply h ⟨1,by rw [Int.mul_one]; rfl⟩

theorem jscale : Level s h x ↔ ∃ u, Level s 0 u ∧ x = s.pow h * u := by
  simp only [lvl_safe,Scale.pow]
  rw [lvl_iff,powZ_nat s.hz s.hm]

theorem JMod.same (x : K) : JMod s h x x := by
  unfold JMod; rw [subS]; exact s.zero _

theorem JMod.add (hx : JMod s h x y) (hu : JMod s h u v) : JMod s h (x+u) (y+v) := by
  unfold JMod; rw [cross]; exact Level.add hx hu

theorem JMod.symm (hx : JMod s h x y) : JMod s h y x := by
  have t := (s.zero (h:Int)).sub hx
  have e : 0 - (x-y) = y-x := by
    have z : y-x+(x-y) = 0 := by rw [← cross,addC y,subS]
    rw [← z,addSub]
  rwa [e] at t

theorem JMod.trans (hx : JMod s h x y) (hy : JMod s h y u) : JMod s h x u := by
  have t := Level.add hx hy
  rwa [← cross,addC y u,cross,subS,addZ] at t

theorem JMod.left (hx : JMod s h x y) (hu : Level s 0 u) : JMod s h (u*x) (u*y) := by
  unfold JMod; rw [← distS]; exact Level.left hx hu

theorem JMod.right (hx : JMod s h x y) (hu : Level s 0 u) : JMod s h (x*u) (y*u) := by
  rw [mulC x,mulC y]; exact hx.left hu

theorem JMod.pair (hx : JMod s h x y) (hu : JMod s h u v)
    (su : Level s 0 u) (sy : Level s 0 y) : JMod s h (x*u) (y*v) :=
  (hx.right su).trans (hu.left sy)

theorem JMod.safe (hx : JMod s h x y) (hy : Level s 0 y) : Level s 0 x := by
  have t := (Level.down hx (show (0:Int) ≤ h by omega)).add hy
  rwa [subAdd] at t

theorem JMod.small (hx : JMod s h x y) (hy : Level s h y) : Level s h x := by
  have t := Level.add hx hy
  rwa [subAdd] at t

theorem JMod.noise (hx : JMod s h x y) (hh : 1 ≤ h) (hy : s.E y) : s.E x := by
  have t := s.e.add (lvl_noise hx (by omega)) hy
  rwa [subAdd] at t

theorem jzero (hx : Level s h x) : JMod s h x 0 := by
  unfold JMod; rwa [subZ]

theorem JMod.plus (hx : JMod s h x y) (hu : Level s h u) : JMod s h (x+u) y := by
  have t := hx.add (jzero hu); rwa [addZ] at t

theorem JMod.before (hx : JMod s h x y) (hu : Level s h u) : JMod s h (u+x) y := by
  rw [addC]; exact hx.plus hu

theorem jnoiseL (hx : Level s 0 x) (hy : s.E y) : s.E (x*y) := lvl_safe.mp hx _ hy

theorem jnoiseR (hx : s.E x) (hy : Level s 0 y) : s.E (x*y) := by
  rw [mulC]; exact jnoiseL hy hx

end Layer
