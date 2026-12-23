import JointTable

/-! Algebra in the local quotient. We never cancel a nonzero residue
without first proving that it is a unit. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {s : Scale K} {h : Nat} {a b P Q X Y F W α β H : K}

local instance : Std.Associative (α := K) (· * ·) := ⟨mulA⟩
local instance : Std.Commutative (α := K) (· * ·) := ⟨mulC⟩

variable (T : JointTable s h a b P Q X Y F W α β H)
variable (sa : Level s 0 a) (sb : Level s 0 b)
variable (sF : Level s 0 F) (sW : Level s 0 W) (sα : Level s 0 α) (sβ : Level s 0 β)
include T sa sb sF sW

theorem JointTable.safeH : Level s 0 H :=
  T.yy'.safe ((sa.times sF).add (sb.times sW))

include sα sβ

theorem JointTable.live (hh : 1 ≤ h) (sP : Level s 0 P) (sQ : Level s 0 Q) :
    ¬ s.E H ∧ ¬ s.E X ∧ ¬ s.E Y ∧ ¬ s.E F ∧ ¬ s.E W := by
  have non : ¬ s.E ((α*β)*H) := fun e => s.e.proper (T.cc'.symm.noise hh e)
  have sh := T.safeH sa sb sF sW
  refine ⟨fun e => non (jnoiseL (sα.times sβ) e),
    fun e => non (jnoiseR (jnoiseR (T.cy.noise hh (jnoiseL sb e)) sβ) sh),
    fun e => non (jnoiseR (jnoiseL sα (T.yc.noise hh (jnoiseL sa e))) sh),?_,?_⟩
  · intro e
    apply non
    rw [mulC α,mulA]
    exact jnoiseL sβ (T.cy'.noise hh (jnoiseL sP e))
  · intro e
    apply non
    rw [mulA]
    exact jnoiseL sα (T.yc'.noise hh (jnoiseL sQ e))

theorem JointTable.quadratic (sP : Level s 0 P) (sQ : Level s 0 Q) :
    JMod s h (a*F*(a*F)+H*H) (a*F*H) := by
  have sh := T.safeH sa sb sF sW
  have sA := sa.times sF
  have sB := sb.times sW
  have eval {v : K} (sv : Level s 0 v) : JMod s h (α*β*H*v) v := by
    have d := T.cc'.right sv
    rwa [mulC 1,mulO] at d
  have mid : JMod s h (α*β*(a*F*(b*W))) H := by
    apply (T.cc.right (sA.times sB)).trans
    rw [mulC (_+_),dist]
    have left := (T.cy.symm.pair T.yc'.symm (sQ.times sW) sα).right sA
    have right := (T.yc.symm.pair T.cy'.symm (sP.times sF) sβ).right sB
    rw [show b*X*(Q*W)*(a*F) = a*F*(b*W)*(Q*X) by ac_rfl,
      show α*(β*H)*(a*F) = α*β*H*(a*F) by ac_rfl] at left
    rw [show a*Y*(P*F)*(b*W) = a*F*(b*W)*(P*Y) by ac_rfl,
      show β*(α*H)*(b*W) = α*β*H*(b*W) by ac_rfl] at right
    exact ((left.trans (eval sA)).add (right.trans (eval sB))).trans T.yy'.symm
  have prod := mid.right sh
  rw [show α*β*(a*F*(b*W))*H = α*β*H*(a*F*(b*W)) by ac_rfl] at prod
  have eq := (eval (sA.times sB)).symm.trans prod
  apply ((JMod.same _).add eq.symm).trans
  rw [← dist]
  exact T.yy'.symm.left sA

theorem JointTable.lift (hh : 1 ≤ h) (sP : Level s 0 P) (sQ : Level s 0 Q)
    {n d : Int} (en : JMod s h (a*F) (s.z n)) (ed : JMod s h H (s.z d)) :
    ¬ s.E (s.z d) ∧ Level s h (s.z (n*n+d*d-n*d)) := by
  have sn := s.safe (s.int n)
  have sd := s.safe (s.int d)
  have sh := T.safeH sa sb sF sW
  have sA := sa.times sF
  refine ⟨fun e => (T.live sa sb sF sW sα sβ hh sP sQ).1 (ed.noise hh e),?_⟩
  rw [s.hz.sub,s.hz.add,s.hz.mul,s.hz.mul,s.hz.mul]
  exact ((en.pair en sA sn).add (ed.pair ed sh sd)).symm.trans
    ((T.quadratic sa sb sF sW sα sβ sP sQ).trans (en.pair ed sh sn))

end Layer
