import JointGeo
import JointLocal
import JointPatch
import JointBuild

/-! Common tensors for the two shortest lists with multiplicities 2+1. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat} {a : Fin 3 → Nat} {c : Fin 4}

theorem jointNecessary (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (cap : ∀ i, a i ≤ h) {Z G : JTensor K}
    (ok : AxisSupport z m a h c Z G) (rl : Realizes [0,0,1] Z) (rr : Realizes [0,1,1] Z) :
    (∀ i, a i = h) ∧ ∃ t : Int, m^h ∣ t*t-t+1 := by
  have atScale (s : Scale K) (ez : s.z = z) (em : s.m = m) (top : TopRing s.E) :
      (∀ i, a i = h) ∧ ∃ n d : Int, ¬ s.E (s.z d) ∧ Level s h (s.z (n*n+d*d-n*d)) := by
    have localOK : AxisSupport s.z s.m a h c Z G := by rw [ez,em]; exact ok
    obtain ⟨D⟩ := jointGeometry top hh cap localOK rl rr
    exact D.localRoot localOK top hh cap
  obtain ⟨E,e,ext,top⟩ := maximal (multipleNoise hz hm)
  exact ⟨(atScale ⟨z,m,hz,hm,E,e,ext⟩ rfl rfl top).1,
    jointPatch hz hm hh (fun s ez em t => (atScale s ez em t).2)⟩

/-- Proposition 9. Both list predicates are inside the same existential. -/
theorem jointDirections (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (cap : ∀ i, a i ≤ h) (c : Fin 4) :
    (∃ Z G : JTensor K, AxisSupport z m a h c Z G ∧ Realizes [0,0,1] Z ∧ Realizes [0,1,1] Z) ↔
    (∀ i, a i = h) ∧ ∃ t : Int, m^h ∣ t*t-t+1 := by
  constructor
  · rintro ⟨Z,G,ok,rl,rr⟩
    exact jointNecessary hz hm hh cap ok rl rr
  rintro ⟨full,root⟩
  obtain ⟨Z,G,ok,rl,rr,_⟩ := jointBuild hz hm c full root
  exact ⟨Z,G,ok,rl,rr⟩

/-- Under the criterion one may impose the third direction list as well. -/
theorem jointTriple (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (cap : ∀ i, a i ≤ h) (c : Fin 4) :
    (∃ Z G : JTensor K, AxisSupport z m a h c Z G ∧ Realizes [0,0,1] Z ∧ Realizes [0,1,1] Z ∧
      Realizes [0,1,2] Z) ↔ (∀ i, a i = h) ∧ ∃ t : Int, m^h ∣ t*t-t+1 := by
  constructor
  · rintro ⟨Z,G,ok,rl,rr,_⟩
    exact jointNecessary hz hm hh cap ok rl rr
  exact fun p => jointBuild hz hm c p.1 p.2

end Layer
