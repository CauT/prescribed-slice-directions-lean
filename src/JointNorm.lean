import JointEntries

/-! The two coefficients of the star are multiples of the modulus. We
treat both axes at once by cancelling one coefficient against an entry. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {s : Scale K} {h : Nat} {c : Fin 4} {Z G : JTensor K} {a : Fin 3 → Nat}

variable {p t : K}

theorem jcancel (top : TopRing s.E)
    (heavy : ∀ P, Level s 0 P → p = s.pow h * P → ¬ s.E P)
    (est : Level s h (p*t)) : Level s 0 t := by
  obtain ⟨u,su,eq⟩ := jscale.mp est
  by_cases low : Level s h p
  · obtain ⟨P,sP,hP⟩ := jscale.mp low
    obtain ⟨F,e,ext,alt⟩ := ratioChoice s.e P (lvl_safe.mp sP)
    rw [top F e ext] at alt
    obtain h'|⟨v,sv,hv⟩ := alt
    · exact False.elim (heavy P sP hP h')
    rw [hP,mulA] at eq
    have z := cancelL (arPower s.hz s.hm h) eq
    have a := su.left (s.safe sv)
    rwa [← z,← mulA,hv,mulC 1,mulO] at a
  obtain ⟨v,hv⟩ := divide p 1 (fun e => low (e.symm ▸ s.zero _))
  have sm := less_inv top low hv.symm
  rw [powZ_nat s.hz s.hm] at sm
  have a := su.left (s.safe (show Safe s.E (v * s.pow h) from fun _ e => s.e.mul sm e))
  rwa [mulA,← eq,← mulA,← hv,mulC 1,mulO] at a

theorem jlast {x u i j l : Fin 4} {A B : K}
    (sa : Level s 0 A) (sb : Level s 0 B)
    (hz : Level s h (Z (word3 x u l))) :
    JMod s h (jcell Z x u i j l A B)
      (Z (word3 i j l) + A * Z (word3 x j l) + B * Z (word3 i u l)) :=
  (JMod.same _).plus ((hz.left sb).left sa)

variable (ok : AxisSupport s.z s.m a h c Z G) (D : JointBox s h c Z)
include ok

theorem JointBox.hOrd (l : Fin 4) (lc : l ≠ c) :
    JMod s h (D.H l) (Z (word3 D.y D.y l)) := by
  rw [← D.eqYY]
  have rx := ((jpow s h).times D.sa).down (show (0:Int) ≤ h by omega)
  have ru := ((jpow s h).times D.sb).down (show (0:Int) ≤ h by omega)
  apply (jlast rx ru (jbad ok (.inl D.xu) (.inl ⟨D.xc,D.uc,lc⟩))).trans
  exact ((JMod.same _).plus ((jbad ok (.inl D.xy) (.inl ⟨D.xc,D.yc,lc⟩)).left rx)).plus
    ((jbad ok (.inl D.yu) (.inl ⟨D.yc,D.uc,lc⟩)).left ru)

theorem JointBox.hx : Level s h (D.H D.x) :=
  (D.hOrd ok D.x D.xc).small (jbad ok (.inr D.xy.symm) (.inr (.inl rfl)))

theorem JointBox.hu : Level s h (D.H D.u) :=
  (D.hOrd ok D.u D.uc).small (jbad ok (.inr D.yu) (.inr (.inl rfl)))

theorem JointBox.hy : JMod s h (D.H D.y) 1 :=
  (D.hOrd ok D.y D.yc).trans (jdiag ok _)

theorem JointBox.norm (top : TopRing s.E) : Level s h D.p ∧ Level s h D.q := by
  have rx := (jpow s h).times D.sf
  have ru := (jpow s h).times D.sg
  have le : (0:Int) ≤ h := by omega
  have xc := jbad ok (.inl D.xc) (.inr (.inr (.inl rfl))) (k:=D.x)
  have xu := jbad ok (.inl D.xu) (.inr (.inr (.inl rfl))) (k:=D.x)
  have uc := jbad ok (.inl D.uc.symm) (.inr (.inr (.inr rfl))) (k:=D.u)
  have ux := jbad ok (.inl D.xu) (.inr (.inr (.inr rfl))) (k:=D.u)
  have ax : Level s 0 (Z (word3 c D.u D.x)) := by
    apply jcancel top D.heavyR
    have e := (D.hx ok).left (D.sα.times D.sβ)
    rw [← D.eqCC] at e
    have f := (jlast D.sp D.sq xu).symm.small e
    have g := f.sub ((jbad ok (.inr D.xc.symm) (.inr (.inl rfl))).add (xc.left D.sp))
    rwa [addC,addSub] at g
  have au : Level s 0 (Z (word3 D.x c D.u)) := by
    apply jcancel top D.heavyL
    have e := (D.hu ok).left (D.sα.times D.sβ)
    rw [← D.eqCC] at e
    have f := (jlast D.sp D.sq ux).symm.small e
    have g := f.sub (uc.left D.sq)
    rw [addSub] at g
    have k := g.sub (jbad ok (.inr D.uc.symm) (.inr (.inl rfl)))
    rwa [addC,addSub] at k
  constructor
  · have e := (D.hx ok).left (D.sα.times (((jpow s h).times D.sθ).down le))
    rw [← D.eqCX] at e
    have f := (jlast D.sp (ru.down le) xu).symm.small e
    have g := f.sub (ru.times ax)
    rw [addSub] at g
    have k := g.sub (jbad ok (.inl D.xc.symm) (.inr (.inr (.inr rfl))))
    rw [addC,addSub] at k
    have t := ((jdiag ok D.x).left D.sp).symm.small k
    rwa [mulO] at t
  · have e := (D.hu ok).left ((((jpow s h).times D.sη).down le).times D.sβ)
    rw [← D.eqUC] at e
    have f := (jlast (rx.down le) D.sq ux).symm.small e
    have g := f.sub ((jbad ok (.inl D.uc) (.inr (.inr (.inl rfl)))).add (rx.times au))
    rw [addC,addSub] at g
    have t := ((jdiag ok D.u).left D.sq).symm.small g
    rwa [mulO] at t

end Layer
