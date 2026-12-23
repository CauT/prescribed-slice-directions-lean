import JointAlgebra

/-! Integer representatives for the two ordinary row coefficients.
The off-diagonal ordinary equations are used at twice the precision. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {s : Scale K} {h : Nat} {c : Fin 4} {Z G : JTensor K} {a : Fin 3 → Nat}

variable {A B V X Y W t : K}

theorem jstrip (sa : Level s 0 A) (sb : Level s 0 B) (sx : Level s 0 X)
    (e : Level s ((h:Int)+h) (V + s.pow h*A*Y + s.pow h*B*W + s.pow h*A*(s.pow h*B*X))) :
    Level s ((h:Int)+h) (V + s.pow h*A*Y + s.pow h*B*W) := by
  have p := e.sub (((jpow s h).times sa).mul (((jpow s h).times sb).times sx))
  rwa [addSub] at p

theorem jrepresent (sa : Level s 0 A) (sb : Level s 0 B) (sy : JMod s h Y 1) (sw : Level s h W)
    (entry : ∃ n, V + s.pow h*s.z n = 0)
    (e : Level s ((h:Int)+h) (V + s.pow h*A*Y + s.pow h*B*W)) :
    ∃ n : Int, JMod s h A (s.z n) := by
  have p := e.sub (((jpow s h).times sb).mul sw)
  rw [addSub] at p
  have q := ((jpow s h).times sa).mul (show Level s h (Y-1) from sy)
  rw [distS,mulO] at q
  have z := (s.zero ((h:Int)+h)).add q
  rw [← subS V,← cross] at z
  have r := p.sub z
  rw [peel] at r
  obtain ⟨n,hn⟩ := entry
  have d := r.sub (show Level s ((h:Int)+h) (V + s.pow h*s.z n) by rw [hn]; exact s.zero _)
  rw [cross,subS,addC (0:K),addZ,← distS] at d
  have d' := (lvl_shift (s:=s) (x:=A-s.z n) (j:=(h:Int)+h) h).mp
    (by rw [powZ_nat s.hz s.hm]; exact d)
  rw [show (h:Int)+h-h=h by omega] at d'
  exact ⟨n,d'⟩

variable (ok : AxisSupport s.z s.m a h c Z G) (D : JointBox s h c Z)
include ok

theorem JointBox.repA : ∃ n : Int, JMod s h D.a (s.z n) := by
  have e := (((jpow s h).times D.sθ).mul (D.hx ok))
  rw [← D.eqYX] at e
  have xx := jbad ok (.inl D.xu) (.inr (.inr (.inl rfl)))
  exact jrepresent D.sa D.sg (jdiag ok D.x)
    (jbad ok (.inl D.yu) (.inl ⟨D.yc,D.uc,D.xc⟩))
    (joff ok (.inl D.xy.symm) (.inr (.inr (.inr rfl))))
    (jstrip D.sa D.sg (xx.down (by omega)) e)

theorem JointBox.repB : ∃ n : Int, JMod s h D.b (s.z n) := by
  have e := (((jpow s h).times D.sη).mul (D.hu ok))
  rw [← D.eqUY] at e
  have uu := jbad ok (.inl D.xu) (.inr (.inr (.inr rfl)))
  unfold jcell at e
  have p := jstrip D.sf D.sb (uu.down (by omega)) e
  rw [addA,addC (_*_ * _),← addA] at p
  exact jrepresent D.sb D.sf (jdiag ok D.u)
    (jbad ok (.inl D.xy) (.inl ⟨D.xc,D.yc,D.uc⟩))
    (joff ok (.inl D.yu.symm) (.inr (.inr (.inl rfl)))) p

include D in
theorem JointBox.localRoot (top : TopRing s.E) (hh : 1 ≤ h) (cap : ∀ i, a i ≤ h) :
    (∀ i, a i = h) ∧ ∃ n d : Int, ¬ s.E (s.z d) ∧ Level s h (s.z (n*n+d*d-n*d)) := by
  obtain ⟨lp,lq⟩ := D.norm ok top
  obtain ⟨P,sP,ep⟩ := jscale.mp lp
  obtain ⟨Q,sQ,eq⟩ := jscale.mp lq
  have T := D.table ok cap sP sQ ep eq
  have sF := jcovered ok cap (word3 D.x D.y c)
  have sW := jcovered ok cap (word3 D.y D.u c)
  obtain ⟨_,nX,nY,nF,_⟩ := T.live D.sa D.sb sF sW D.sα D.sβ hh sP sQ
  constructor
  · intro i
    rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
    · apply jprice ok _ _ rfl _ nX (cap 0)
      intro j ne
      rcases show j=1 ∨ j=2 by omega with rfl|rfl
      · exact D.uc
      · exact D.yc
    · apply jprice ok _ _ rfl _ nY (cap 1)
      intro j ne
      rcases show j=0 ∨ j=2 by omega with rfl|rfl
      · exact D.xc
      · exact D.yc
    · apply jprice ok _ _ rfl _ nF (cap 2)
      intro j ne
      rcases show j=0 ∨ j=1 by omega with rfl|rfl
      · exact D.xc
      · exact D.yc
  obtain ⟨i,hi⟩ := D.repA ok
  obtain ⟨j,hj⟩ := D.repB ok
  obtain ⟨f,hf⟩ := jgrid ok cap (word3 D.x D.y c)
  obtain ⟨w,hw⟩ := jgrid ok cap (word3 D.y D.u c)
  have en := hi.right sF
  have ew := hj.right sW
  have ed := T.yy'.trans (en.add ew)
  refine ⟨i*f,i*f+j*w,T.lift D.sa D.sb sF sW D.sα D.sβ hh sP sQ ?_ ?_⟩
  · rw [s.hz.mul,← hf]
    exact en
  · rw [s.hz.add,s.hz.mul,s.hz.mul,← hf,← hw]
    exact ed

end Layer
