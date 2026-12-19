import LayerVal
import LayerPower
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat}
variable {s : Scale K} {b : Budget A} {H : Int} {c : X} {T : Tensor A X K}
variable {l : List X} {al : List A} {bs : List (Piece A X K)}

variable {x y r : K} {i j : Int}
theorem lvl_iff : Level s i x ↔ ∃ u, Safe s.E u ∧ x = powZ s.z s.m i * u := by
  have eq : i = (i.toNat:Int) - (-i).toNat := (Int.toNat_sub_toNat_neg i).symm
  have mult := powZ_rule s.hz s.hm i _ _ eq
  constructor
  · intro h
    obtain ⟨u,su,hu⟩ := h.asRatio _ _ eq
    exact ⟨u,su,cancelL (arPower s.hz s.hm (-i).toNat) (by rw [← mulA _ (powZ _ _ _), mult]; exact hu)⟩
  · rintro ⟨u,su,rfl⟩
    exact ⟨_,_,eq,u,su,by unfold Scale.pow; rw [← mulA,mult]⟩

theorem lvl_safe : Level s 0 x ↔ Safe s.E x := by
  rw [lvl_iff,powZ_zero s.hz s.hm]
  constructor
  · rintro ⟨a,sa,rfl⟩; rwa [mulC,mulO]
  exact fun h => ⟨_,h,by rw [mulC,mulO]⟩

theorem lvl_scale (s : Scale K) (i : Int) : Level s i (powZ s.z s.m i) :=
  lvl_iff.mpr ⟨1,safeOne _,(mulO _).symm⟩

theorem lvl_shift (i : Int) : Level s j (powZ s.z s.m i * x) ↔ Level s (j-i) x := by
  constructor
  · intro h
    have r := (lvl_scale s (-i)).mul h
    rwa [← mulA,powZ_mul s.hz s.hm,show -i+i=0 by omega,powZ_zero s.hz s.hm,mulC 1,mulO,
      show -i+j=j-i by omega] at r
  · intro h
    exact ((lvl_scale s i).mul h).down (by omega)

theorem lvl_noise (hx : Level s i x) (hp : 0 < i) : s.E x := by
  obtain ⟨u,su,eq⟩ := (hx.down (show 1 ≤ i by omega)).asRatio 1 0 rfl
  rw [s.powZero,mulC 1,mulO,Scale.pow,Int.pow_succ,Int.pow_zero,Int.one_mul,mulC] at eq
  exact eq.symm ▸ su _ (s.ext.1 _ ⟨1,by rw [Int.mul_one]⟩)

theorem cancelR {x y z : K} (ne : z ≠ 0) (eq : x*z = y*z) : x = y :=
  cancelL ne (by rwa [mulC z,mulC z])

theorem less_inv (top : TopRing s.E) (no : ¬ Level s i x) (unit : r * x = 1) :
    s.E (r * powZ s.z s.m i) := by
  obtain ⟨F,n,ef,u,su,alt⟩ := comparable s.e x (powZ s.z s.m i)
  rw [top F n ef] at su
  rcases alt with eq | eq
  · have inv : r * powZ s.z s.m i = u := by rw [eq,swap,unit,mulO]
    rw [inv]
    obtain ⟨G,g,eg,sm|big⟩ := ratioChoice s.e u su
    · rwa [top G g eg] at sm
    · obtain ⟨a,sa,ha⟩ := big
      rw [top G g eg] at sa
      exact False.elim (no (lvl_iff.mpr ⟨a,sa,by rw [eq,mulC _ a,← mulA,ha,mulC,mulO]⟩))
  · exact False.elim (no (lvl_iff.mpr ⟨u,su,eq.trans (mulC _ _)⟩))

theorem unit_safe (top : TopRing s.E) (u : s.E (x-1)) (e : y*x = 1) : Level s 0 y := by
  by_cases h : Level s 0 y
  · exact h
  have r := less_inv top h (show x*y=1 by rw [mulC,e])
  rw [powZ_zero s.hz s.hm,mulO] at r
  exact False.elim (s.e.proper (peel x 1 ▸ s.e.sub r u))

end Layer
