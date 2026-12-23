import JointGeoProject
import JointLevel

/-! Coordinates of the common projected tensor. Read both systems of
equations using the same ordinary pivot and the same local scale. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {s : Scale K} {h : Nat} {c : Fin 4} {Z G : JTensor K} {a : Fin 3 → Nat}

theorem jointGeometry (top : TopRing s.E) (hh : 1 ≤ h) (cap : ∀ i, a i ≤ h)
    (ok : AxisSupport s.z s.m a h c Z G)
    (rl : Realizes [0,0,1] Z) (rr : Realizes [0,1,1] Z) :
    Nonempty (JointBox s h c Z) := by
  obtain ⟨⟨L⟩,⟨R⟩⟩ := jtwo top hh cap ok rl rr
  obtain ⟨xu,y,xy,yu,yc,rows,cols⟩ := jointCells top hh ok L R
  obtain ⟨a,sa,ea⟩ := jscale.mp (R.lo y xy.symm yc)
  obtain ⟨b,sb,eb⟩ := jscale.mp (L.lo y yu yc)
  obtain ⟨f,sf,ef⟩ := jscale.mp (R.lo L.u xu.symm L.uc)
  obtain ⟨g,sg,eg⟩ := jscale.mp (L.lo R.u xu R.uc)
  obtain ⟨η,sη,eη⟩ := jscale.mp (L.po y yu)
  obtain ⟨θ,sθ,eθ⟩ := jscale.mp (R.po y xy.symm)
  refine ⟨⟨R.u,y,L.u,xy,xu,yu,R.uc,yc,L.uc,
    R.L c,R.lc,L.L c,L.lc,a,sa,b,sb,f,sf,g,sg,L.P c y,L.pc _ yc,R.P c y,R.pc _ yc,
    η,sη,θ,sθ,R.heavy,L.heavy,
    fun l => jcell Z R.u L.u y y l (R.L y) (L.L y),?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro l
    rw [ea,eb]
  · intro l
    rw [← eb,rows c y l (.inl rfl) yu]
  · intro l
    rw [← ea,cols y c l xy.symm (.inl rfl)]
  · intro l
    rw [rows c c l (.inl rfl) L.uc.symm,cols y c l xy.symm (.inl rfl),mulA]
  · intro l
    rw [← eg,← eθ,rows c R.u l (.inl rfl) xu,cols y R.u l xy.symm (.inr rfl),mulA]
  · intro l
    rw [← ef,← eη,rows L.u c l (.inr rfl) L.uc.symm,cols y c l xy.symm (.inl rfl),mulA]
  · intro l
    rw [← ea,← eg,← eθ,cols y R.u l xy.symm (.inr rfl)]
  · intro l
    rw [← ef,← eb,← eη,rows L.u y l (.inr rfl) yu]

end Layer
