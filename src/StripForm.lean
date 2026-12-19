import Strip
import Bands

/-! A table records the label at every slot on every axis. -/
namespace Bands
open Diagonal Diagonal.Laws Strip
open scoped Classical
universe u
variable {A : Type} {r n : Nat} {K : Type u}
abbrev Table (A : Type) (r n : Nat) := A → Slot r n → Fin n
def valid (c : A → Bool) (x : Table A r n) := ∀ i, Good (c i) (x i)
def base (A : Type) (r n : Nat) : Table A r n := fun _ p => p.2
def readAt (x : Table A r n) (p : Slot r n) : A → Fin n := fun i => x i p

def flipAt (p q j : Slot r n) := if j = p then q else if j = q then p else j
noncomputable def changeAt (a : A) (p q : Slot r n) (x : Table A r n) : Table A r n :=
  fun i j => if i = a then x i (flipAt p q j) else x i j

theorem flip_twice (p q j : Slot r n) : flipAt p q (flipAt p q j) = j := by
  by_cases e : p = q
  · subst q; by_cases h : j = p <;> simp [flipAt,h]
  by_cases h : j = p
  · simp [h,flipAt,Ne.symm e]
  by_cases f : j = q
  · simp [f,flipAt,Ne.symm e]
  simp [flipAt,h,f]

theorem change_twice (a : A) (p q : Slot r n) (x : Table A r n) :
    changeAt a p q (changeAt a p q x) = x := by
  funext i j
  by_cases h : i = a <;> simp [changeAt,h,flip_twice]

variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1]
noncomputable def term (w : Table A r n → K) (F : Slot r n → Tensor A (Fin n) K) (x : Table A r n) :=
  w x * prod (fun p => F p (readAt x p)) (slots r n)

noncomputable def form (l : List (Table A r n)) (w : Table A r n → K)
    (F : Slot r n → Tensor A (Fin n) K) := total (term w F) l
end Bands
