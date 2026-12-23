import JointGeoView

/-! Nestedness by a contraction. Impose three equations in four unknowns
on the second coordinate. The contraction is nonzero on a near-diagonal
column. Its first coordinate therefore supplies a nonzero vector on the
line which is also a linear combination of the two plane generators. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {s : Scale K} {h : Nat} {c : Fin 4} {Z G : JTensor K} {a : Fin 3 → Nat}

variable {T : JArray K}

def JNear (s : Scale K) (h : Nat) (T : JArray K) :=
  ∀ t, JMod s h (T t t t) 1 ∧ ∀ j, j ≠ t → Level s h (T t j t)

omit [Laws K] in
private theorem jall4 (j : Fin 4) : j ∈ [0,1,2,3] := by
  simp; omega

theorem jfunctional (top : TopRing s.E) (f g k : Fin 4 → K) :
    ∃ v : Fin 4 → K, Perp [0,1,2,3] [f,g,k] v ∧
      (∀ j, Level s 0 (v j)) ∧ ∃ t, v t = 1 := by
  obtain ⟨w,perp,j,mem,nz⟩ := nonzeroPerp 0 [1,2,3] (by decide) [f,g,k] rfl
  obtain ⟨t,_,div⟩ := best s.e top w [0,1,2,3] (by simp)
  obtain ⟨q,_,e⟩ := div j mem
  obtain ⟨r,inv⟩ := divide _ 1 (show w t ≠ 0 from fun d => nz (by rw [e,d,mulZ]))
  refine ⟨_,scalePerp perp r,?_,t,inv.symm⟩
  intro i
  obtain ⟨a,sa,ia⟩ := div i (jall4 i)
  rw [ia,swap,← inv,mulO]
  exact s.safe sa

theorem jlive (near : JNear s h T) (hh : 1 ≤ h) {v : Fin 4 → K}
    (reg : ∀ j, Level s 0 (v j)) {t : Fin 4} (ut : v t = 1) :
    dotOn [0,1,2,3] v (fun j => T t j t) ≠ 0 := by
  have rem := totalExcept (Level s h) (s.zero _) (fun x y => Level.add x y)
    (fun j => v j * T t j t) [0,1,2,3] t (by decide) (jall4 t)
    (fun j ne => ((near t).2 j ne).left (reg j))
  intro dead
  unfold dotOn at dead
  dsimp only at rem
  rw [dead,ut,mulC 1,mulO] at rem
  have bad : JMod s h 0 1 := JMod.trans rem (near t).1
  exact s.e.proper (bad.symm.noise hh s.e.zero)

private theorem dotJAdd (v f g : Fin 4 → K) :
    dotOn [0,1,2,3] v (fun j => f j + g j) =
      dotOn [0,1,2,3] v f + dotOn [0,1,2,3] v g := by
  simp only [dotOn,dist,total_add]

private theorem dotJScale (v f : Fin 4 → K) (r : K) :
    dotOn [0,1,2,3] v (fun j => r * f j) = r * dotOn [0,1,2,3] v f := by
  simp only [dotOn,total,dist,mulZ,swap _ r]

def JSide.col (R : JSide s h c (jflip T)) (t : Fin 4) :=
  if t = R.u then (1:K) else 0 - R.L t

variable (L : JSide s h c T) (R : JSide s h c (jflip T))

theorem jplaneSum (p q a b x y u v : K) :
    (p*x + q*y) * a + (p*u+q*v) * b =
      p * (x * a + u * b) + q * (y*a + v*b) := by
  rw [mulC (_ + _) a,dist,mulC (_ + _) b,dist,shuffle]
  rw [swap a,swap a,swap b,swap b,mulC a,mulC a,mulC b,mulC b,dist,dist]

theorem jnest (top : TopRing s.E) (hh : 1 ≤ h) (near : JNear s h T) :
    ∀ {x y t}, x ≠ c → y ≠ c → x ≠ L.u → y ≠ L.u → x ≠ y → t = c ∨ t = L.u →
      R.col t = L.P t x * R.col x + L.P t y * R.col y := by
  obtain ⟨v,perp,reg,k,ut⟩ := jfunctional top L.k R.f R.g
  have vf : dotOn [0,1,2,3] v R.f = 0 := perp _ (by simp)
  have vg : dotOn [0,1,2,3] v R.g = 0 := perp _ (by simp)
  have vl : dotOn [0,1,2,3] v L.k = 0 := perp _ (by simp)
  let D (i : Fin 4) := dotOn [0,1,2,3] v (fun j => T i j k)
  let A := dotOn [0,1,2,3] v (fun j => L.U j k)
  let B := dotOn [0,1,2,3] v (fun j => L.V j k)
  let C := dotOn [0,1,2,3] v (fun j => R.W j k)
  have plane (i) : D i = L.f i * A + L.g i * B := by
    dsimp only [D]
    have e : (fun j => T i j k) = fun j =>
        L.f i * L.U j k + (L.g i * L.V j k + L.W i k * L.k j) := by
      funext j; rw [L.rep,mulC (L.k j)]
    rw [e,dotJAdd,dotJAdd,dotJScale,dotJScale,dotJScale,vl,mulZ,addZ]
  have line (i) : D i = R.k i * C := by
    dsimp only [D]
    have e : (fun j => T i j k) = fun j =>
        R.U i k * R.f j + (R.V i k * R.g j + R.k i * R.W j k) := by
      funext j
      exact (R.rep j i k).trans (by rw [mulC (R.f j),mulC (R.g j)])
    rw [e,dotJAdd,dotJAdd,dotJScale,dotJScale,dotJScale,vf,vg,mulZ,mulZ,
      addC (0:K),addZ,addC (0:K),addZ]
  have col (i) : D i = R.col i * D R.u := by
    by_cases iu : i = R.u
    · subst i; rw [JSide.col,if_pos rfl,mulC 1,mulO]
    rw [line,line,JSide.col,if_neg iu,← mulA,jnegative,jneg (R.lk i iu)]
  have nz : D R.u ≠ 0 :=
    fun e => jlive near hh reg ut (show D k = 0 by rw [col k,e,mulZ])
  intro x y t xc yc xu yu xy ht
  obtain ⟨f,g⟩ := L.read xc yc xu yu xy ht
  apply cancelR nz
  rw [mulC (_ + _) (D R.u),dist,mulC (D R.u),mulC (D R.u),mulA,mulA,← col,← col,← col]
  rw [plane,plane,plane,f,g,jplaneSum]

end Layer
