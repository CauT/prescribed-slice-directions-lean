import JointGeoChart
import FixedObstruction

/-! A decomposed array, with the single slice on its second coordinate.
Exchanging coordinates allows the same arguments to be used twice. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {s : Scale K} {h : Nat} {c : Fin 4} {Z G : JTensor K} {a : Fin 3 → Nat}

abbrev JArray (K : Type) := Fin 4 → Fin 4 → Fin 4 → K

def jflip (T : JArray K) : JArray K := fun i j l => T j i l

structure JSide (s : Scale K) (h : Nat) (c : Fin 4) (T : JArray K) where
  u : Fin 4
  uc : u ≠ c
  f : Fin 4 → K
  g : Fin 4 → K
  k : Fin 4 → K
  U : Fin 4 → Fin 4 → K
  V : Fin 4 → Fin 4 → K
  W : Fin 4 → Fin 4 → K
  rep : ∀ i j l, T i j l = f i * U j l + (g i * V j l + k j * W i l)
  L : Fin 4 → K
  lk : ∀ t, t ≠ u → k t + L t * k u = 0
  lc : Level s 0 (L c)
  lo : ∀ t, t ≠ u → t ≠ c → Level s h (L t)
  heavy : ∀ p, Level s 0 p → L c = s.pow h * p → ¬ s.E p
  P : Fin 4 → Fin 4 → K
  pc : ∀ v, v ≠ c → Level s 0 (P c v)
  po : ∀ v, v ≠ u → Level s h (P u v)
  read : ∀ {x y t}, x ≠ c → y ≠ c → x ≠ u → y ≠ u → x ≠ y → t = c ∨ t = u →
    f t = P t x * f x + P t y * f y ∧ g t = P t x * g x + P t y * g y

def jarr (Z : JTensor K) (i j : Fin 3) : JArray K :=
  fun r t l => Z (sectionWord i j (fun _ => l) r t)

theorem jside (top : TopRing s.E) (hh : 1 ≤ h) (cap : ∀ i, a i ≤ h)
    (ok : AxisSupport s.z s.m a h c Z G)
    {i j : Fin 3} (ij : i ≠ j) (i2 : i ≠ 2) (j2 : j ≠ 2)
    (rl : Realizes [i,i,j] Z) : Nonempty (JSide s h c (jarr Z i j)) := by
  obtain ⟨bs,axes,rep⟩ := rl
  match bs with
  | [⟨i',f,r,hr⟩,⟨i'',g,v,hv⟩,⟨j',k,w,hw⟩] =>
    simp at axes
    obtain ⟨e₁,e₂,e₃⟩ := axes
    subst i' i'' j'
    let ps : List (Piece (Fin 3) (Fin 4) K) := [⟨i,f,r,hr⟩,⟨i,g,v,hv⟩,⟨j,k,w,hw⟩]
    obtain ⟨l,len,⟨B⟩⟩ := jsetup top hh cap ok (bs:=ps) rep rfl
    have L : factors ps j = [k] := by simp [factors,ps,ij]
    have P : factors ps i = [f,g] := by simp [factors,ps,ij.symm]
    obtain ⟨u,pu,single⟩ := jlinePivot B (i:=j) len (by rw [L]; rfl)
    have free := B.other pu i ij
    refine ⟨⟨u,pu.1,f,g,k,
      fun t l => r (sectionWord i j (fun _ => l) c t),
      fun t l => v (sectionWord i j (fun _ => l) c t),
      fun z l => w (sectionWord i j (fun _ => l) z c),?_,
      fun t => B.R j t u,fun t tu => jlineRead B single tu (by rw [L]; simp),
      jstarSafe B cap j u,?_,?_,fun t z => 0 - B.R i t z,
      fun z _ => (s.zero 0).sub (jstarSafe B cap i z),
      fun z zu => (s.zero h).sub (B.tail free z zu),?_⟩⟩
    · intro z t m
      unfold jarr
      rw [rep]
      simp only [total,Piece.value,addZ]
      rw [hr (sectionWord i j (fun _ => m) z t) (sectionWord i j (fun _ => m) c t)
            (by intro e ne; simp [sectionWord,ne]),
          hv (sectionWord i j (fun _ => m) z t) (sectionWord i j (fun _ => m) c t)
            (by intro e ne; simp [sectionWord,ne]),
          hw (sectionWord i j (fun _ => m) z t) (sectionWord i j (fun _ => m) z c)
            (by intro e ne; simp [sectionWord,ne])]
      simp [sectionWord,ij.symm]
    · intro t tu tc
      exact B.tail ((List.mem_cons.mp (jfree B single tu)).resolve_left tc) u tu.symm
    · exact fun p _ e => jheavy B cap ok (by simp [ps,i2.symm,j2.symm]) j2 single p e
    · intro x y t xc yc xu yu xy ht
      exact ⟨jplaneRead B free pu.1 xc yc xu yu xy ht (by rw [P]; simp),
        jplaneRead B free pu.1 xc yc xu yu xy ht (by rw [P]; simp)⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at axes

theorem jtwo (top : TopRing s.E) (hh : 1 ≤ h) (cap : ∀ i, a i ≤ h)
    (ok : AxisSupport s.z s.m a h c Z G) (rl : Realizes [0,0,1] Z) (rr : Realizes [0,1,1] Z) :
    Nonempty (JSide s h c (fun i j l => Z (word3 i j l))) ∧
    Nonempty (JSide s h c (fun i j l => Z (word3 j i l))) := by
  refine ⟨jside top hh cap ok (by decide) (by decide) (by decide) rl,?_⟩
  have pr : Realizes [1,1,0] Z :=
    rr.reorder ((List.Perm.swap 1 0 [1]).trans (.cons 1 (.swap 1 0 [])))
  have view := jside top hh cap ok (by decide) (by decide) (by decide) pr
  have eq : jarr Z 1 0 = fun i j l => Z (word3 j i l) := by
    funext i j l
    unfold jarr
    apply congrArg Z
    funext r
    by_cases z : r = 0
    · subst r; rfl
    simp [sectionWord,word3,z]
  rwa [eq] at view

end Layer
