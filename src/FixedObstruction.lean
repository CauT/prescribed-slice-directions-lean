import FixedKernel
import FixedSections
import LayerPower

/-! In a (1,2,0) decomposition, annihilating the two second-axis
factors makes both matrix sections land on one line. The first
section's kernel then maps under the second to a different line than
the second section's kernel under the first. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star
variable {A X K : Type}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]

/-- Rearranging the summands preserves the tensor itself. -/
theorem Realizes.reorder {L L' : List A} {Z : Tensor A X K}
    (r : Realizes L Z) (perm : L.Perm L') : Realizes L' Z := by
  induction perm generalizing Z with
  | nil => exact r
  | trans _ _ ih jh => exact jh (ih r)
  | cons a _ ih =>
    obtain ⟨_|⟨p,ps⟩,eq,rep⟩ := r
    · contradiction
    obtain ⟨rfl,sz⟩ := List.cons.inj eq
    let T : Tensor A X K := fun w => total (fun q : Piece A X K => q.value w) ps
    obtain ⟨qs,axis,out⟩ := ih (Z:=T) ⟨ps,sz,fun _ => rfl⟩
    exact ⟨p::qs,by rw [List.map_cons,axis],fun w =>
      (rep w).trans (congrArg (p.value w + ·) (out w))⟩
  | swap a b l =>
    obtain ⟨_|⟨p,_|⟨q,qs⟩⟩,eq,rep⟩ := r
    · contradiction
    · cases eq
    have ⟨e,f⟩ := List.cons.inj eq
    obtain ⟨e',f'⟩ := List.cons.inj f
    refine ⟨q::p::qs,by simp only [List.map_cons,e,e',f'],?_⟩
    intro w
    rw [rep]
    simp only [total]
    rw [← addA,addC (p.value w),addA]

variable {Z : Tensor (Fin 3) (Fin 4) K}
private abbrev Vec (K : Type) := Fin 4 → K

private def dot4 (v w : Vec K) : K :=
  total (fun j => v j * w j) [0,1,2,3]

private def sectionAt (Z : Tensor (Fin 3) (Fin 4) K) (i k : Fin 4) : Vec K :=
  fun j => Z (word3 i j k)

private theorem otherCoordinate {v : Vec K} {p b : K}
    (hb : b ≠ 0) (nz : ∃ j ∈ [0,1,2,3], v j ≠ 0)
    (h₃ : v 3 * b = 0)
    {i : Fin 4} (hi : i = 0 ∧ v 1 = 0 ∨ i = 1 ∧ v 0 = 0)
    (hs : v i * p + v 2 * (0-b) = 0) : v i ≠ 0 := by
  have kill {t : K} (h : t*b = 0) : t = 0 :=
    cancelL hb (by rw [mulC b,h,mulZ])
  intro zi
  obtain ⟨v0,v1⟩ : v 0 = 0 ∧ v 1 = 0 := by
    rcases hi with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> exact ⟨by assumption,by assumption⟩
  have v2 : v 2 = 0 := by
    apply kill
    rw [zi,mulC 0,mulZ,addC,addZ,distS,mulZ] at hs
    simpa only [hs,addC (0:K),addZ] using (subAdd (0:K) (v 2*b))
  obtain ⟨j,hj,ne⟩ := nz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl
  · exact ne v0
  · exact ne v1
  · exact ne v2
  · exact ne (kill h₃)

/-- The section pair forces a failure at the reversed multiplicities.
The nonzero vectors used below are obtained by imposing three
homogeneous linear equations in four unknowns. -/
theorem twoSectionsObstruct {p b : K} (rows : TwoSections Z p b) (hb : b ≠ 0) :
    ¬ Realizes [0,1,1] Z := by
  intro real
  obtain ⟨f,g,t,F,line⟩ := commonLine (by decide) real
  let R := fun k => F (fun _ => k)
  have test (k : Fin 4) : ∃ v : Vec K, (∃ j ∈ [0,1,2,3], v j ≠ 0) ∧
      (∀ i, dot4 v (sectionAt Z i k) = 0) ∧
      ∀ i l, dot4 v (sectionAt Z i l) = f i * dot4 v (R l) := by
    obtain ⟨v,kill,nz⟩ := nonzeroPerp (0 : Fin 4) [1,2,3] (by decide) [g,t,R k] rfl
    have out (i l) : dot4 v (sectionAt Z i l) = f i * dot4 v (R l) :=
      line [0,1,2,3] v (kill g (by simp)) (kill t (by simp)) i (fun _ => l)
    have aux : dot4 v (R k) = 0 := kill (R k) (by simp)
    exact ⟨v,nz,fun i => by rw [out,aux,mulZ],out⟩
  have xx (v) : dot4 v (sectionAt Z 0 0) = v 0 := by
    simp [dot4,sectionAt,total,fun j => (rows j).1,mulO,mulZ,addZ]
  have yy (v) : dot4 v (sectionAt Z 1 1) = v 1 := by
    simp [dot4,sectionAt,total,fun j => (rows j).2.2.2.1,mulO,mulZ,addZ,addC (0:K)]
  obtain ⟨v,vn,vx,lv⟩ := test 0
  have x0 := (xx v).symm.trans (vx 0)
  have y0 : v 1 ≠ 0 := by
    refine otherCoordinate (p:=p) hb vn ?_ (.inr ⟨rfl,x0⟩) ?_
    · simpa [dot4,sectionAt,total,fun j => (rows j).2.1,mulZ,addZ,addC (0:K)] using vx 1
    · simpa [dot4,sectionAt,total,fun j => (rows j).2.2.1,mulZ,addZ,addC (0:K)] using vx 3
  obtain ⟨w,wn,wy,lw⟩ := test 1
  have y1 := (yy w).symm.trans (wy 1)
  have x1 : w 0 ≠ 0 := by
    refine otherCoordinate (p:=p) hb wn ?_ (.inl ⟨rfl,y1⟩) ?_
    · simpa [dot4,sectionAt,total,fun j => (rows j).2.2.2.2.1,mulZ,addZ,addC (0:K)] using wy 0
    · simpa [dot4,sectionAt,total,fun j => (rows j).2.2.2.2.2,mulZ,addZ,addC (0:K)] using wy 3
  have nz : dot4 v (R 1) ≠ 0 :=
    fun eq => y0 (by rw [← yy v,lv,eq,mulZ])
  have paired : sectionAt Z 0 1 = sectionAt Z 1 0 := by
    funext j
    exact (rows j).2.2.2.2.1.trans (rows j).2.1.symm
  have f0 : f 0 = 0 := by
    apply cancelL nz
    rw [mulC,← lv,paired,vx,mulZ]
  exact x1 (by rw [← xx w,lw,f0,mulC 0,mulZ])

end Layer
