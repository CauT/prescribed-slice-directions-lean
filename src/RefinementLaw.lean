import MidTheorems
import RefinementEndpoints

/-! The entire interval 0 ≤ b ≤ h, including the jump at the first step. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {b h d : Nat} {a : Fin d → Nat}
variable {slots : List (Fin d)} {w l : Fin d}

theorem midLaw (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 4 ≤ d) (hh : 1 ≤ h) (bh : b ≤ h)
    (nd : slots.Nodup) (len : slots.length = d-1) (out : w ∉ slots)
    (hl : l ∈ slots) (least : ∀ i ∈ slots, a l ≤ a i)
    (cap : axisMax a slots ≤ h) (c : Fin d) :
    (∃ Z G : Tensor (Fin d) (Fin d) K, MidSupport z m a b h c Z G ∧ Realizes slots Z) ↔
      (b = 0 ∧ axisMax a slots = h) ∨
        (d-1)*h - total a slots + (a l + axisMax a slots + b - h) ≤ a w := by
  by_cases zero : b = 0
  · subst b
    rw [midIntegralCutoff hz hm hd hh nd len out hl least c,axisIntegralCutoff]
    split <;> omega
  rw [midDirections hz hm hd (by omega) bh nd len out hl least cap c]
  omega

/-- If the active budgets are h,0,...,0 the first step costs (d-2)h+1. -/
theorem midOnePeak (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 4 ≤ d) (hh : 1 ≤ h) (bh : b ≤ h)
    (nd : slots.Nodup) (len : slots.length = d-1) (out : w ∉ slots)
    {u : Fin d} (hu : u ∈ slots) (peak : a u = h)
    (others : ∀ j ∈ slots, j ≠ u → a j = 0) (c : Fin d) :
    (∃ Z G : Tensor (Fin d) (Fin d) K, MidSupport z m a b h c Z G ∧ Realizes slots Z) ↔
      b = 0 ∨ (d-2)*h + b ≤ a w := by
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil (slots.erase u) (by
    have p := List.length_erase_of_mem hu
    intro e; rw [e,List.length_nil] at p; omega)
  obtain ⟨lu,mem⟩ := nd.mem_erase_iff.mp hl
  have al := others l mem lu
  have top : axisMax a slots = h := by
    apply Nat.le_antisymm
    · apply axisMax_le.mpr
      intro j hj
      by_cases ju : j = u
      · rw [ju,peak]; exact Nat.le_refl _
      rw [others j hj ju]; omega
    have p := axisMax_le.mp (Nat.le_refl (axisMax a slots)) u hu
    omega
  have sum : total a slots = h := by
    have e := Tabulate.permErase u slots hu
    obtain ⟨_,mem',uniq⟩ := axisPermFacts e
    have p := (graphPermTotal a (uniq nd) nd mem').symm
    rw [p,total,peak,graphEqTotal a (fun _ => 0) (fun j hj =>
      others j (nd.mem_erase_iff.mp hj).2 (nd.mem_erase_iff.mp hj).1),graphConstTotal]
    omega
  rw [midLaw hz hm hd hh bh nd len out mem (fun j _ => by omega) (by omega) c,top,al,sum,
    show d-1=d-2+1 by omega,Nat.succ_mul]
  omega

end Layer
