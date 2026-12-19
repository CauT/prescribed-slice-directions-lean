import AxisTable

/-! The fixed directions expose the effect of the unused fourth axis. -/
namespace Layer
open Bands

def cornerCaps (v : Nat) (i : Fin 4) : Nat :=
  if i = 3 then v else if i = 2 then 0 else 1

theorem axisCornerFour (v : Nat) : AxisPattern (cornerCaps v) 5 [0,1,2] ↔ 14 ≤ v := by
  have least (i) (_ : i ∈ ([0,1,2] : List (Fin 4))) : cornerCaps v 2 ≤ cornerCaps v i :=
    Nat.zero_le _
  rw [axisTable_iff (n:=4) (slots:=([0,1,2] : List (Fin 4))) (by decide) rfl,
      axisLowTable (slots:=([0,1,2] : List (Fin 4))) (h:=5) (l:=2) (a:=cornerCaps v)
        (by decide) (by decide) (by decide) rfl (w:=3) (by decide) (by decide) least
        (by change 1 ≤ 5; decide)]
  change 3*5+0+1 ≤ 2+v ↔ _
  omega

end Layer
