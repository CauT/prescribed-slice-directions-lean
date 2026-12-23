import JointNorm

/-! Read the two sections at the shared pivot and at the star. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {s : Scale K} {h : Nat} {c : Fin 4} {Z G : JTensor K} {a : Fin 3 → Nat}

variable {x u i j l : Fin 4} {A B : K}
variable (ok : AxisSupport s.z s.m a h c Z G) (cap : ∀ i, a i ≤ h)
include ok cap

theorem jreduce (sa : Level s 0 A) (sb : Level s 0 B) (base : Level s h (Z (word3 i j l))) :
    JMod s h (jcell Z x u i j l (s.pow h*A) (s.pow h*B))
      (A*(s.pow h*Z (word3 x j l))+B*(s.pow h*Z (word3 i u l))) := by
  have last := ((jpow s h).times sa).times ((jcovered ok cap (word3 x u l)).left sb)
  rw [← mulA B,mulC B] at last
  unfold jcell
  apply JMod.plus _ last
  rw [mulC (s.pow h) A,mulA,mulC (s.pow h) B,mulA B]
  exact ((JMod.same _).before base).add (.same _)

theorem jdiagReduce (sa : Level s 0 A) (sb : Level s 0 B)
    (xx : Level s h (Z (word3 x c c))) (uu : Level s h (Z (word3 c u c))) :
    JMod s h (jcell Z x u c c c (s.pow h*A) (s.pow h*B)) 1 := by
  have last := ((jpow s h).times sa).times ((jcovered ok cap (word3 x u c)).left sb)
  rw [← mulA B,mulC B] at last
  have le : (0:Int) ≤ h := by omega
  exact (((jdiag ok c).plus (xx.left (((jpow s h).times sa).down le))).plus
    (uu.left (((jpow s h).times sb).down le))).plus last

omit ok cap in
theorem jdrop {v : K} (sa : Level s 0 A) (sm : Level s h v) :
    Level s h (A*(s.pow h*v)) := (sm.left (s.safe (s.int _))).left sa

omit ok cap in
theorem jfirst {v w k : K} (e : JMod s h v (w+k)) (sm : Level s h w) :
    JMod s h v k := e.trans ((JMod.same _).before sm)

omit ok cap in
theorem jsecond {v w k : K} (e : JMod s h v (w+k)) (sm : Level s h k) :
    JMod s h v w := e.trans ((JMod.same _).plus sm)

structure JointTable (s : Scale K) (h : Nat) (a b P Q X Y F W α β H : K) : Prop where
  cy : JMod s h α (b*X)
  yc : JMod s h β (a*Y)
  cc : JMod s h (α*β) (Q*X+P*Y)
  yy' : JMod s h H (a*F+b*W)
  cy' : JMod s h (α*H) (P*F)
  yc' : JMod s h (β*H) (Q*W)
  cc' : JMod s h ((α*β)*H) 1

variable (D : JointBox s h c Z)

theorem JointBox.table {P Q : K} (sP : Level s 0 P) (sQ : Level s 0 Q)
    (ep : D.p = s.pow h * P) (eq : D.q = s.pow h * Q) :
    JointTable s h D.a D.b P Q
      (s.pow h * Z (word3 c D.u D.y)) (s.pow h * Z (word3 D.x c D.y))
      (s.pow h * Z (word3 D.x D.y c)) (s.pow h * Z (word3 D.y D.u c))
      D.α D.β (D.H c) := by
  have mul {v : K} (sv : Level s 0 v) : JMod s h v (v * D.H D.y) := by
    have t := (D.hy ok).left sv
    rw [mulO] at t
    exact t.symm
  have xyy := jbad ok (.inl D.xy) (.inr (.inr (.inr rfl)))
  have yuy := jbad ok (.inl D.yu) (.inr (.inr (.inl rfl)))
  have xcc := jbad ok (.inl D.xc) (.inr (.inr (.inr rfl)))
  have cuc := jbad ok (.inl D.uc.symm) (.inr (.inr (.inl rfl)))
  have cyy := jbad ok (.inl D.yc.symm) (.inr (.inr (.inr rfl)))
  have ycy := jbad ok (.inl D.yc) (.inr (.inr (.inl rfl)))
  have ccy := jbad ok (.inr D.yc.symm) (.inr (.inl rfl))
  have yyc := jbad ok (.inr D.yc) (.inr (.inl rfl))
  have cyc := jbad ok (.inl D.yc.symm) (.inr (.inr (.inl rfl)))
  have ycc := jbad ok (.inl D.yc) (.inr (.inr (.inr rfl)))
  constructor
  · apply (mul D.sα).trans
    rw [← D.eqCY,ep]
    exact jfirst (jreduce ok cap sP D.sb cyy) (jdrop sP xyy)
  · apply (mul D.sβ).trans
    rw [← D.eqYC,eq]
    exact jsecond (jreduce ok cap D.sa sQ ycy) (jdrop sQ yuy)
  · apply (mul (D.sα.times D.sβ)).trans
    rw [← D.eqCC,ep,eq,addC]
    exact jreduce ok cap sP sQ ccy
  · rw [← D.eqYY]
    exact jreduce ok cap D.sa D.sb yyc
  · rw [← D.eqCY,ep]
    exact jsecond (jreduce ok cap sP D.sb cyc) (jdrop D.sb cuc)
  · rw [← D.eqYC,eq]
    exact jfirst (jreduce ok cap D.sa sQ ycc) (jdrop D.sa xcc)
  · rw [← D.eqCC,ep,eq]
    exact jdiagReduce ok cap sP sQ xcc cuc

end Layer
