import RingLift
import RingRationals
import RingMask
import AxisGap

/-! Classification over the cyclic ring, with the order and multiplicity
of every direction prescribed. The intermediate field is concrete. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
variable {d n h u q : Nat} {m : Int} {a : Fin d → Nat}
variable {L : List (Fin d)} {b : Budget (Fin d)}

/-- A word mask and any prescribed direction list commute with reduction.
There is no minimality assumption. -/
theorem wordResidueIff {F : WordRule d n} (hm : 2 ≤ m) (hd : 3 ≤ d)
    (cap : WordCap F u) (size : m^(u+h) = (q:Int)+1) :
    (∃ H : Tensor (Fin d) (Fin n) (Fin (q+1)), WordResidue m u F H ∧ Realizes L H) ↔
      ∃ Z G : Tensor (Fin d) (Fin n) FractionField,
        ((∀ w, Multiple fracInt (m^h) (G w)) ∧ WordGrid fracInt m F Z G) ∧ Realizes L Z := by
  have leg := ringLiftIff (A:=Fin d) (L:=L) fracInt_spec fracInt_rat
    (indices n) (indices_nd n) indices_mem ((intPowerAdd m u h).symm.trans size)
  constructor
  · rintro ⟨H,ok,r⟩
    obtain ⟨B,rep,accept⟩ := wordLift fracInt_spec hm hd cap ok
    obtain ⟨Z,G,obs,err,slots⟩ := (leg B).mp (by rwa [funext rep])
    exact ⟨Z,G,⟨err,accept Z G obs⟩,slots⟩
  rintro ⟨Z,G,⟨err,ok⟩,slots⟩
  obtain ⟨B,clear,mask⟩ := wordReduce q fracInt_spec hm hd cap ok
  exact ⟨_,mask,(leg B).mpr ⟨Z,G,clear,err,slots⟩⟩

theorem axisResidueDirections (hm : 2 ≤ m) (hh : 1 ≤ h) (hd : 3 ≤ d) (hn : 2 ≤ n)
    (cap : ∀ i, a i ≤ u) (size : m^(u+h) = (q:Int)+1) (c : Fin n) (len : L.length = n-1) :
    (∃ H : Tensor (Fin d) (Fin n) (Fin (q+1)), AxisResidue m u a c H ∧ Realizes L H) ↔
      AxisPattern a h L := by
  unfold AxisResidue
  rw [wordResidueIff hm hd (axisCap cap) size,← axisDirections fracInt_spec hm hh hd hn a c len]
  constructor
  · rintro ⟨Z,G,ok,r⟩
    have fit := (axisSupport_words (a:=a) (c:=c) hd).mpr ok
    exact ⟨Z,G,fit,r,len ▸ r.uses,profileLower fracInt_spec hm hh hd (axisSupported fit)⟩
  rintro ⟨Z,G,ok,r,_⟩
  exact ⟨Z,G,(axisSupport_words hd).mp ok,r⟩

private theorem cornerCap {v : Nat} (hv : v ≤ 14) (i : Fin 4) : cornerCaps v i ≤ 14 := by
  unfold cornerCaps
  split
  · exact hv
  split <;> decide

theorem ringCornerFour {v : Nat} (hv : v ≤ 14) (c : Fin 4) :
    (∃ H : Tensor (Fin 4) (Fin 4) (Fin 524288),
      AxisResidue 2 14 (cornerCaps v) c H ∧ Realizes [0,1,2] H) ↔ 14 ≤ v :=
  (axisResidueDirections (L:=[0,1,2]) (m:=2) (h:=5) (q:=524287) (by decide) (by decide) (by decide)
    (by decide) (cornerCap hv) (by decide) c rfl).trans (axisCornerFour v)

/-- Whenever changing only the cap at w makes the list infeasible, every
successful tensor violates the tighter ideal at some word on that face. -/
theorem axisResidueSharp (hm : 2 ≤ m) (hh : 1 ≤ h) (hd : 3 ≤ d) (hn : 2 ≤ n)
    {c : Fin n} {b : Fin d → Nat} (cap : ∀ i, b i ≤ u) (size : m^(u+h) = (q:Int)+1)
    (len : L.length = n-1) (w : Fin d) (same : ∀ i, i ≠ w → a i = b i)
    (no : ¬ AxisPattern b h L) {H : Tensor (Fin d) (Fin n) (Fin (q+1))}
    (ok : AxisResidue m u a c H) (rep : Realizes L H) :
    ∃ y, y w = c ∧ (∀ j, j ≠ w → y j ≠ c) ∧
      ¬ ∃ t : Fin (q+1), H y = residue q (m^(u-b w)) * t := by
  apply Classical.byContradiction
  intro fail
  apply no
  refine (axisResidueDirections hm hh hd hn cap size c len).mp ⟨H,⟨ok.1,?_⟩,rep⟩
  intro y i j ne nz
  obtain ⟨k,hit,only,diff,pay⟩ := ok.2 y i j ne nz
  refine ⟨k,hit,only,diff,?_⟩
  by_cases e : k = w
  · subst k
    exact Classical.byContradiction fun gap => fail ⟨y,hit,only,gap⟩
  rwa [← same k e]

theorem ringCornerOdd {c : Fin 4} {H : Tensor (Fin 4) (Fin 4) (Fin 524288)}
    (ok : AxisResidue 2 14 (cornerCaps 14) c H) (rep : Realizes [0,1,2] H) :
    ∃ y, y 3 = c ∧ (∀ j, j ≠ 3 → y j ≠ c) ∧ ¬ ∃ t, H y = 2*t := by
  have same (i) (ne : i ≠ 3) : cornerCaps 14 i = cornerCaps 13 i := by
    simp only [cornerCaps,if_neg ne]
  exact axisResidueSharp (q:=524287) (h:=5) (by decide) (by decide) (by decide)
    (by decide) (cornerCap (v:=13) (by decide)) (by decide) rfl 3 same
    (fun yes => (by decide : ¬ 14 ≤ 13) ((axisCornerFour 13).mp yes)) ok rep

end Layer
