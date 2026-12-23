import JointEntries

/-! Both decompositions are reduced over the same maximal multiplier ring.
A row on a one-dimensional axis cannot send its pivot to an element of
the modulus times the noise ideal. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {s : Scale K} {h : Nat} {c : Fin 4} {Z G : JTensor K} {a : Fin 3 → Nat}

variable {bs : List (Piece (Fin 3) (Fin 4) K)} {l : List (Fin 4)}
abbrev JBench (s : Scale K) (a : Fin 3 → Nat) (h : Nat) (c : Fin 4) (Z : JTensor K)
    (bs : List (Piece (Fin 3) (Fin 4) K)) (l : List (Fin 4)) :=
  Bench s (axisBudget a) h c Z bs l (indices 3)

theorem jsetup (top : TopRing s.E) (hh : 1 ≤ h) (cap : ∀ i, a i ≤ h)
    (ok : AxisSupport s.z s.m a h c Z G) (rep : Represents bs Z) (len : bs.length = 3) :
    ∃ l, l.length = 3 ∧ Nonempty (JBench s a h c Z bs l) := by
  obtain ⟨xs,nd,all,lx⟩ := ordinaryList c
  obtain ⟨i,j,k,ij,ik,jk⟩ := threeAxes (d:=3) (by decide)
  have sh : Sheet bs Z xs c (indices 3) :=
    ⟨rep,indices_nd 3,indices_mem,nd,all,twoOthers i j k ij ik jk,⟨i⟩⟩
  have valid := axisValid s.hz (by decide) ok
  have old : Admissible s.z s.m h h c Z G := ⟨jgrid ok cap,valid.2⟩
  have prof := arithmetic s.hz s.hm old (k:=0) hh
  rw [Int.pow_zero,s.hz.one] at prof
  obtain ⟨F,f,ef,g,cover⟩ := covering sh (prof.extend s.e s.ext)
  obtain ⟨_,cnt,part⟩ := exclusive _ sh.nd sh.all (List.nodup_cons.mp nd).2
    (by omega : bs.length ≤ xs.length) g cover
  have fe : Extends F s.E := by rw [top F f ef]; exact .refl _
  obtain ⟨diag,off⟩ := arEntries s.hz old
  exact ⟨xs,by omega,⟨⟨sh,fun i => (g i).lift fe,cnt,part,top,by omega,
    fun y => s.denom _ (valid.1 y),fun t => s.multiply h (diag t),
    fun y i j ne no => s.multiply h (off y i j ne no)⟩⟩⟩

variable (B : JBench s a h c Z bs l)
variable {i j : Fin 3} {x y t : Fin 4}
include B

theorem jstarSafe (cap : ∀ i, a i ≤ h) (i : Fin 3) (x : Fin 4) :
    Level s 0 (B.S i x) := by
  by_cases e : x = c
  · rw [e,B.starUnit]; exact s.one
  have raw := B.raw i x e
  rw [axisOne] at raw
  exact raw.down (by have := cap i; omega)

theorem jheavy (cap : ∀ i, a i ≤ h) (ok : AxisSupport s.z s.m a h c Z G)
    (miss : 2 ∉ bs.map Piece.axis) (i2 : i ≠ 2)
    (single : ∀ t, B.piv i t → t = x)
    (P : K) (eq : B.S i x = s.pow h * P) : ¬ s.E P := by
  intro small
  have main := B.noiseTest B.S B.starKill (fun _ => c) (by
    intro v diff live
    have piv (k) (n : v k ≠ c) : B.piv k (v k) := B.hit (by simp) n (live k)
    let w := fun k => B.S k (v k)
    by_cases ci : v i = c
    · have c2 : v 2 = c :=
        Classical.byContradiction fun n => miss (B.used (piv 2 n))
      obtain ⟨k,n⟩ := Classical.not_forall.mp (fun e => diff (funext e))
      have zero : Z v + G v = 0 := by
        apply Classical.byContradiction
        intro nz
        obtain ⟨r,_,rest⟩ := (ok.2.2 v k i (by rw [ci]; exact n) nz).2.1
        by_cases ri : r = i
        · subst r; exact rest 2 i2.symm c2
        · exact rest i (Ne.symm ri) ci
      have high := (s.zero (h:Int)).sub (s.multiply h (ok.1 v))
      rw [← zero,addSub] at high
      exact lvl_noise (high.times (levelProd _ _ (fun j _ => jstarSafe B cap j _))) B.pos
    obtain ⟨zs,_,_,split⟩ := isolate (K:=K) (indices 3) (indices_nd _) i (indices_mem _)
    have wi : w i = s.pow h * P := by rw [show w i = B.S i (v i) from rfl,single _ (piv i ci),eq]
    change s.E (Z v * prod w (indices 3))
    rw [split,wi,← mulA,← mulA,mulC (Z v)]
    exact jnoiseR (jnoiseL (jcovered ok cap v) small)
      (levelProd _ _ (fun j _ => jstarSafe B cap j _)))
  rw [prodUnit _ _ (fun k _ => B.starUnit k),mulO] at main
  exact s.e.proper (by simpa only [peel] using s.e.sub main (lvl_noise (B.diag c) B.pos))

omit [Laws K] in
theorem jlinePivot (len : l.length = 3) (card : (factors bs i).length = 1) :
    ∃ x, B.piv i x ∧ ∀ t, B.piv i t → t = x := by
  have cnt := B.count i
  obtain ⟨x,px⟩ : ∃ x, B.piv i x := by
    apply Classical.byContradiction
    intro none
    have bound := Strip.count (List.nodup_cons.mp B.sh.xn).2 (ys:=(B.fr i).free)
      (fun t ht => Classical.byContradiction fun n =>
        none ⟨t,fun e => (List.nodup_cons.mp B.sh.xn).1 (e ▸ ht),n⟩)
    omega
  refine ⟨x,px,?_⟩
  intro t pt
  exact (List.mem_cons.mp (listFull _ l (List.nodup_cons.mpr ⟨px.2,(B.fr i).nd⟩ :
    (x :: (B.fr i).free).Nodup) (by rw [List.length_cons]; omega) (by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|h
      · exact B.mem px.1
      · exact (B.fr i).sub _ h) t (B.mem pt.1))).resolve_right pt.2

end Layer
