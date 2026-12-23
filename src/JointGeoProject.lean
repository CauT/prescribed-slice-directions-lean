import JointGeoNested

/-! Coordinate identities after projecting away the two lines. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {s : Scale K} {h : Nat} {c : Fin 4} {Z G : JTensor K} {a : Fin 3 → Nat}
variable {T : JArray K} (L : JSide s h c T) (R : JSide s h c (jflip T))

theorem jseparate (top : TopRing s.E) (hh : 1 ≤ h) (near : JNear s h T) :
    R.u ≠ L.u := by
  intro eq
  obtain ⟨x,y,xc,xu,yc,yu,xy⟩ := jtwoExtra c L.u L.uc.symm
  have e := jnest L R top hh near xc yc xu yu xy (.inr rfl)
  have reg (t) (tc : t ≠ c) (tu : t ≠ L.u) : Level s 0 (R.col t) := by
    have tx := fun d : t = R.u => tu (d.trans eq)
    rw [JSide.col,if_neg tx]
    exact (s.zero _).sub ((R.lo _ tx tc).down (by omega))
  have high := ((L.po x xu).times (reg x xc xu)).add ((L.po y yu).times (reg y yc yu))
  rw [← e,JSide.col,if_pos eq.symm] at high
  exact high.proper (by omega)

theorem jrowRelation (top : TopRing s.E) (hh : 1 ≤ h) (near : JNear s h T)
    (xu : R.u ≠ L.u) {t y : Fin 4} (ht : t = c ∨ t = L.u)
    (yc : y ≠ c) (yu : y ≠ L.u) (xy : R.u ≠ y) :
    L.P t R.u + R.L t = L.P t y * R.L y := by
  have tx : t ≠ R.u := by
    rcases ht with rfl|rfl
    · exact R.uc.symm
    · exact xu.symm
  have e := jnest L R top hh near R.uc yc xu yu xy ht
  rw [JSide.col,if_neg tx,JSide.col,if_pos rfl,mulO,JSide.col,if_neg xy.symm,
      distS,mulZ] at e
  have z : L.P t R.u + R.L t + (0 - L.P t y * R.L y) = 0 := by
    rw [addA,addC (R.L t),← addA,← e,subAdd]
  rw [jneg z,peel]

private theorem jmerge (f g w p a b d r t e : K) (kill : p + e * r = 0) :
    f*a + (g*b + p*w) + e * (f*d + (g*t + r*w)) =
      f * (a + e*d) + g * (b + e*t) := by
  rw [dist,dist e,swap e f,swap e g,← mulA e r,shuffle,shuffle (g*b)]
  have gone : p*w + e*r*w = 0 := by
    rw [mulC p,mulC (e*r),← dist,kill,mulZ]
  rw [gone,addZ,← dist,← dist]

theorem jpartial (j l : Fin 4) (ju : j ≠ L.u)
    {x y t : Fin 4} (xc : x ≠ c) (yc : y ≠ c) (xu : x ≠ L.u) (yu : y ≠ L.u)
    (xy : x ≠ y) (ht : t = c ∨ t = L.u) :
    T t j l + L.L j * T t L.u l =
    L.P t x * (T x j l + L.L j * T x L.u l) +
    L.P t y * (T y j l + L.L j * T y L.u l) := by
  let A := L.U j l + L.L j * L.U L.u l
  let B := L.V j l + L.L j * L.V L.u l
  have e i : T i j l + L.L j * T i L.u l = L.f i * A + L.g i * B := by
    rw [L.rep,L.rep]
    exact jmerge _ _ _ _ _ _ _ _ _ _ (L.lk j ju)
  obtain ⟨f,g⟩ := L.read xc yc xu yu xy ht
  rw [e,e,e,f,g,jplaneSum]

def jrect (T : JArray K) (x u i j l : Fin 4) (A B : K) :=
  T i j l + A * T x j l + B * T i u l + A * (B * T x u l)

theorem jrectFlip (T : JArray K) (x u i j l : Fin 4) (A B : K) :
    jrect T x u i j l A B = jrect (jflip T) u x j i l B A := by
  unfold jrect jflip
  rw [swap A B,addA _ (A * _),addC (A * _),← addA]

theorem jrectLine (top : TopRing s.E) (hh : 1 ≤ h) (near : JNear s h T)
    (xu : R.u ≠ L.u) {y : Fin 4} (yc : y ≠ c) (yu : y ≠ L.u) (xy : R.u ≠ y)
    (i j l : Fin 4) (ht : i = c ∨ i = L.u) (ju : j ≠ L.u) :
    jrect T R.u L.u i j l (R.L i) (L.L j) =
    L.P i y * jrect T R.u L.u y j l (R.L y) (L.L j) := by
  let E (k : Fin 4) := T k j l + L.L j * T k L.u l
  have e (t) : jrect T R.u L.u t j l (R.L t) (L.L j) = E t + R.L t * E R.u := by
    dsimp only [jrect,E]
    rw [dist,← addA,addA _ (R.L t * T _ _ _),addC (R.L t * T _ _ _),← addA]
  have eq : E i = L.P i R.u * E R.u + L.P i y * E y :=
    jpartial L j l ju R.uc yc xu yu xy ht
  have rel := jrowRelation L R top hh near xu ht yc yu xy
  rw [e,e,eq,addC (L.P i R.u * _),addA,mulC (L.P i R.u),mulC (R.L i),← dist,
    rel,mulC (E R.u),mulA,← dist]


theorem jointCells (top : TopRing s.E) (hh : 1 ≤ h)
    (ok : AxisSupport s.z s.m a h c Z G)
    (L : JSide s h c (fun i j l => Z (word3 i j l)))
    (R : JSide s h c (fun i j l => Z (word3 j i l))) :
    R.u ≠ L.u ∧ ∃ y, R.u ≠ y ∧ y ≠ L.u ∧ y ≠ c ∧
      (∀ i j l, (i = c ∨ i = L.u) → j ≠ L.u →
        jcell Z R.u L.u i j l (R.L i) (L.L j) =
          L.P i y * jcell Z R.u L.u y j l (R.L y) (L.L j)) ∧
      (∀ i j l, i ≠ R.u → (j = c ∨ j = R.u) →
        jcell Z R.u L.u i j l (R.L i) (L.L j) =
          R.P j y * jcell Z R.u L.u i y l (R.L i) (L.L y)) := by
  let T : JArray K := fun i j l => Z (word3 i j l)
  have left : JNear s h T := fun t =>
    ⟨jdiag ok t,fun j ne => jbad ok (.inl (Ne.symm ne)) (.inr (.inr (.inl rfl)))⟩
  have right : JNear s h (jflip T) := fun t =>
    ⟨jdiag ok t,fun j ne => jbad ok (.inl ne) (.inr (.inr (.inr rfl)))⟩
  have xu := jseparate L R top hh left
  obtain ⟨p,q,pc,pu,qc,qu,pq⟩ := jtwoExtra c L.u L.uc.symm
  obtain ⟨y,xy,yu,yc⟩ : ∃ y, R.u ≠ y ∧ y ≠ L.u ∧ y ≠ c := by
    by_cases e : R.u = p
    · exact ⟨q,fun d => pq (e.symm.trans d),qu,qc⟩
    exact ⟨p,e,pu,pc⟩
  refine ⟨xu,y,xy,yu,yc,jrectLine L R top hh left xu yc yu xy,?_⟩
  intro i j l ix ht
  change jrect T R.u L.u i j l (R.L i) (L.L j) =
    R.P j y * jrect T R.u L.u i y l (R.L i) (L.L y)
  rw [jrectFlip T,jrectFlip T]
  exact jrectLine R L top hh right xu.symm yc xy.symm yu.symm j i l ht ix

end Layer
