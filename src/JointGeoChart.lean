import JointGeoRows

/-! Sparse expressions for the annihilating rows. A two-dimensional
separated space is read at its two pivots, in either order. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {s : Scale K} {h : Nat} {c : Fin 4} {Z G : JTensor K} {a : Fin 3 → Nat}

variable {x y u t : Fin 4}

private theorem sumPerm4 (f : Fin 4 → K) {l r : List (Fin 4)} (eq : l.Perm r) :
    total f l = total f r := by
  induction eq with
  | nil => rfl
  | cons i _ ih => rw [total,total,ih]
  | swap i j m => rw [total,total,total,total,← addA,addC (f j),addA]
  | trans _ _ ih jh => exact ih.trans jh

theorem jneg {A B : K} (eq : A+B=0) : A = 0-B := by
  rw [← eq,addSub]

theorem jnegative (A B : K) : (0-A)*B = 0 - A*B := by
  rw [mulC,distS,mulZ,mulC]

variable {bs : List (Piece (Fin 3) (Fin 4) K)} {l : List (Fin 4)}
variable (B : JBench s a h c Z bs l) {i j : Fin 3}
include B

omit [Laws K] in
theorem jfree (single : ∀ x, B.piv i x → x = u)
    (tu : t ≠ u) : t ∈ c :: (B.fr i).free := by
  by_cases tc : t = c
  · exact List.mem_cons.mpr (.inl tc)
  exact List.mem_cons_of_mem _ (Classical.byContradiction fun n =>
    tu (single _ ⟨tc,n⟩))

omit [Laws K] in
theorem jrowKill (ht : t ∈ c :: (B.fr i).free) :
    Perp (c :: l) (factors bs i) (B.R i t) := by
  rcases List.mem_cons.mp ht with rfl|m
  · exact B.starKill i
  exact (B.fr i).kill _ m

omit B [Laws K] in
theorem jtwoExtra (r s : Fin 4) (ne : r ≠ s) :
    ∃ p q : Fin 4, p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ p ≠ q := by
  have test : ∀ r s : Fin 4, r ≠ s → ¬ ∀ p q : Fin 4,
      ¬ (p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ p ≠ q) := by decide
  exact Classical.byContradiction fun bad => test r s ne (fun p q e => bad ⟨p,q,e⟩)

theorem jlineRead (single : ∀ x, B.piv i x → x = u)
    (tu : t ≠ u) {f : Fin 4 → K} (mem : f ∈ factors bs i) :
    f t + B.R i t u * f u = 0 := by
  have ft := jfree B single tu
  obtain ⟨p,q,pt,pu,qt,qu,pq⟩ := jtwoExtra t u tu
  have nd : [t,u,p,q].Nodup := by simp [tu,pt.symm,qt.symm,pu.symm,qu.symm,pq]
  have all : (c::l).Perm [t,u,p,q] :=
    Tabulate.permExt _ _ B.sh.xn nd (fun v => ⟨fun _ => listFull _ (indices 4) nd
      (by rw [indices_len]; exact Nat.le_refl _) (fun k _ => indices_mem k) v (indices_mem v),fun _ => B.sh.xa v⟩)
  have val := jrowKill B ft _ mem
  have ut : B.R i t t = 1 := ((B.fr i).coeff t ft _ ft).trans (if_pos rfl)
  have zero (v) (vt : v ≠ t) (vu : v ≠ u) : B.R i t v * f v = 0 := by
    rw [Bench.R,(B.fr i).coeff _ ft _ (jfree B single vu),if_neg vt,mulC (0:K),mulZ]
  rw [sumPerm4 _ all,total,total,total,total,total,ut,mulC 1,mulO,
    zero p pt pu,zero q qt qu,addZ,addZ,addZ] at val
  exact val

theorem jplaneRead (free : u ∈ (B.fr i).free) (uc : u ≠ c)
    (xc : x ≠ c) (yc : y ≠ c) (xu : x ≠ u) (yu : y ≠ u) (xy : x ≠ y)
    (ht : t = c ∨ t = u) {f : Fin 4 → K} (mem : f ∈ factors bs i) :
    f t = (0 - B.R i t x) * f x + (0 - B.R i t y) * f y := by
  obtain ⟨w,ft,fw,tw,tx,ty,wx,wy⟩ : ∃ w, t ∈ c :: (B.fr i).free ∧
      w ∈ c :: (B.fr i).free ∧ t ≠ w ∧ t ≠ x ∧ t ≠ y ∧ w ≠ x ∧ w ≠ y := by
    rcases ht with rfl|rfl
    · exact ⟨u,by simp,List.mem_cons_of_mem _ free,uc.symm,xc.symm,yc.symm,xu.symm,yu.symm⟩
    · exact ⟨c,List.mem_cons_of_mem _ free,by simp,uc,xu.symm,yu.symm,xc.symm,yc.symm⟩
  have nd : [t,w,x,y].Nodup := by simp [tw,tx,ty,wx,wy,xy]
  have all : (c::l).Perm [t,w,x,y] :=
    Tabulate.permExt _ _ B.sh.xn nd (fun v => ⟨fun _ => listFull _ (indices 4) nd
      (by rw [indices_len]; exact Nat.le_refl _) (fun k _ => indices_mem k) v (indices_mem v),fun _ => B.sh.xa v⟩)
  have val := jrowKill B ft _ mem
  have ut : B.R i t t = 1 := ((B.fr i).coeff t ft _ ft).trans (if_pos rfl)
  have zw : B.R i t w = 0 := ((B.fr i).coeff t ft _ fw).trans (if_neg tw.symm)
  rw [sumPerm4 _ all,total,total,total,total,total,addZ,ut,zw,mulC 1,mulO,
    mulC (0:K),mulZ,addC (0:K),addZ] at val
  rw [jneg val,jnegative,jnegative,← cross,addZ]

end Layer
