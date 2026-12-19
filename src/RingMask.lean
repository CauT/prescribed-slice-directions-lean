import RingResidue
import ProfileCore

/-! Clearing denominators gives a principal ideal for each permitted word.
The reverse map lifts its multiplier, then restores the integer generator.
This works even when the modulus is unrelated to the clearing power. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
variable {d n u q h : Nat} {m : Int} {a : Fin d → Nat} {b : Budget (Fin d)} {c : Fin n}

abbrev WordRule (d n : Nat) := (Fin d → Fin n) → (Nat → Prop) → Prop

def AxisRule (a : Fin d → Nat) (c : Fin n) : WordRule d n := fun y P =>
  ∃ k, y k = c ∧ (∀ l, l ≠ k → y l ≠ c) ∧ (∃ r s, r ≠ k ∧ s ≠ k ∧ y r ≠ y s) ∧ P (a k)

def BudgetRule (b : Budget (Fin d)) (c : Fin n) : WordRule d n := fun y P =>
  Allowed c y ∧ P (b (fun i => y i ≠ c))

/-- Recover a permitted exponent and keep the same word when the test on
that exponent changes. -/
def WordCap (F : WordRule d n) (u : Nat) :=
  ∀ w (P : Nat → Prop), F w P → ∃ e, e ≤ u ∧ P e ∧ ∀ Q : Nat → Prop, Q e → F w Q

theorem axisCap (cap : ∀ i, a i ≤ u) : WordCap (AxisRule a c) u := by
  rintro w P ⟨k,hk,only,diff,hp⟩
  exact ⟨a k,cap k,hp,fun _ hq => ⟨k,hk,only,diff,hq⟩⟩

theorem budgetCap (cap : ∀ P, b P ≤ u) : WordCap (BudgetRule b c) u :=
  fun w _ hp => ⟨_,cap (fun i => w i ≠ c),hp.2,fun _ hq => ⟨hp.1,hq⟩⟩

def WordCondition {V : Type} [OfNat V 0] (F : WordRule d n)
    (T : Tensor (Fin d) (Fin n) V) (v : V) (P : V → Nat → Prop) :=
  (∀ x, T (fun _ => x) = v) ∧ ∀ y i j, y i ≠ y j → T y ≠ 0 → F y (P (T y))

def WordResidue (m : Int) (u : Nat) (F : WordRule d n) {q : Nat}
    (H : Tensor (Fin d) (Fin n) (Fin (q+1))) : Prop :=
  WordCondition F H (residue q (m^u)) fun x e => ∃ t, x = residue q (m^(u-e)) * t

def AxisResidue (m : Int) (u : Nat) (a : Fin d → Nat) (c : Fin n) {q : Nat}
    (H : Tensor (Fin d) (Fin n) (Fin (q+1))) : Prop := WordResidue m u (AxisRule a c) H

def BudgetResidue (m : Int) (u : Nat) (b : Budget (Fin d)) (c : Fin n) {q : Nat}
    (H : Tensor (Fin d) (Fin n) (Fin (q+1))) : Prop := WordResidue m u (BudgetRule b c) H

variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {F : WordRule d n}

def WordGrid (z : Int → K) (m : Int) (F : WordRule d n) (Z G : Tensor (Fin d) (Fin n) K) :=
  WordCondition F (fun w => Z w + G w) 1 fun x e => ∃ t, z (m^e) * x = z t

private theorem clearPower (hz : IntegerMap z) (hm : 2 ≤ m)
    {j : Nat} (cap : j ≤ u) {x : K} {b : Int} :
    z (m^u) * x = z (m^(u-j)*b) ↔ z (m^j) * x = z b := by
  have eq : z (m^u) = z (m^(u-j)) * z (m^j) := by
    rw [← hz.mul,← intPowerAdd,Nat.sub_add_cancel cap]
  rw [eq,mulA,hz.mul]
  exact ⟨cancelL (arPower hz hm _),congrArg _⟩

/-- Both directions choose an integer array. Fix the diagonal first, even
if its residue vanishes. Off it, zero and every permitted ideal lift separately. -/
private theorem wordChoose {V : Type} [OfNat V 0] (hd : 3 ≤ d) (cap : WordCap F u)
    {T : Tensor (Fin d) (Fin n) V} {v : V} {P : V → Nat → Prop}
    (ok : WordCondition F T v P) (R : Int → V → Prop)
    (zero : R 0 0) (diag : R (m^u) v)
    (other : ∀ e, e ≤ u → ∀ x, P x e → ∃ t, R (m^(u-e)*t) x) :
    ∃ B : Tensor (Fin d) (Fin n) Int, (∀ w, R (B w) (T w)) ∧
      WordCondition F B (m^u) (fun b e => ∃ t, b = m^(u-e)*t) := by
  have entry (w) : ∃ b : Int, R b (T w) ∧ (∀ x, w = (fun _ => x) → b = m^u) ∧
      ∀ i j, w i ≠ w j → b ≠ 0 → F w fun e => ∃ t, b = m^(u-e)*t := by
    by_cases same : ∃ x, w = fun _ => x
    · obtain ⟨x,rfl⟩ := same
      exact ⟨m^u,(ok.1 x).symm ▸ diag,fun _ _ => rfl,fun _ _ ne => (ne rfl).elim⟩
    by_cases dead : T w = 0
    · exact ⟨0,dead.symm ▸ zero,fun x e => (same ⟨x,e⟩).elim,fun _ _ _ nz => (nz rfl).elim⟩
    let i : Fin d := ⟨0,by omega⟩
    obtain ⟨j,ne⟩ := Classical.not_forall.mp
      (show ¬ ∀ j, w j = w i from fun h => same ⟨w i,funext h⟩)
    obtain ⟨e,le,hp,keep⟩ := cap w _ (ok.2 w j i ne dead)
    obtain ⟨t,ht⟩ := other e le _ hp
    exact ⟨_,ht,fun x e => (same ⟨x,e⟩).elim,fun _ _ _ _ => keep _ ⟨_,rfl⟩⟩
  obtain ⟨B,spec⟩ := Classical.axiomOfChoice entry
  exact ⟨B,fun w => (spec w).1,fun x => (spec _).2.1 x rfl,fun w => (spec w).2.2⟩

theorem wordReduce {Z G : Tensor (Fin d) (Fin n) K} (q : Nat)
    (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 3 ≤ d) (cap : WordCap F u)
    (ok : WordGrid z m F Z G) :
    ∃ H : Tensor (Fin d) (Fin n) Int, (∀ w, z (m^u) * (Z w + G w) = z (H w)) ∧
      WordResidue m u F (fun w => residue q (H w)) := by
  obtain ⟨H,eq,diag,off⟩ := wordChoose (m:=m) hd cap ok (fun b x => z (m^u) * x = z b)
    ((mulZ _).trans hz.zero.symm) (mulO _)
    (fun _ le _ ⟨_,eq⟩ => ⟨_,(clearPower hz hm le).mpr eq⟩)
  refine ⟨H,eq,fun x => congrArg (residue q) (diag x),?_⟩
  intro w i j ne live
  have nz : H w ≠ 0 := fun e => live ((congrArg (residue q) e).trans (residue_zero q))
  obtain ⟨_,_,⟨t,ht⟩,keep⟩ := cap w _ (off w i j ne nz)
  exact keep _ ⟨residue q t,(congrArg (residue q) ht).trans (residue_mul q _ _)⟩

theorem wordLift {H : Tensor (Fin d) (Fin n) (Fin (q+1))}
    (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 3 ≤ d) (cap : WordCap F u)
    (ok : WordResidue m u F H) :
    ∃ B : Tensor (Fin d) (Fin n) Int, (∀ w, residue q (B w) = H w) ∧
      ∀ Z G : Tensor (Fin d) (Fin n) K, (∀ w, z (m^u) * (Z w + G w) = z (B w)) →
        WordGrid z m F Z G := by
  obtain ⟨B,rep,diag,off⟩ := wordChoose (m:=m) hd cap ok (fun b x => residue q b = x)
    (residue_zero q) rfl (fun _ _ _ ⟨t,eq⟩ => ⟨t.val,by simp only [residue_mul,residue_rep,eq]⟩)
  refine ⟨B,rep,fun Z G eq => ⟨?_,?_⟩⟩
  · intro x
    apply cancelL (arPower hz hm u)
    rw [eq,diag,mulO]
  intro w i j ne live
  have nz : B w ≠ 0 := fun e =>
    live (cancelL (arPower hz hm u) (by rw [eq,e,hz.zero,mulZ]))
  obtain ⟨_,le,⟨t,ht⟩,keep⟩ := cap w _ (off w i j ne nz)
  exact keep _ ⟨t,(clearPower hz hm le).mp ((eq w).trans (congrArg z ht))⟩

end Layer
