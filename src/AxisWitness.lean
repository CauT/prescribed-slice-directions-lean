import AxisGap
import AlphabetBuild

/-! A fixed single-star tensor whose minimum rank is attained by using the
expensive axis once. The other slices can all lie on one further axis. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {K : Type} {d n h e : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {a : Fin d → Nat}
variable {A B C : Fin n} {j k : Fin d} {slots : List (Fin d)}

def axisMarked (j k : Fin d) (A B C : Fin n) (i : Fin d) :=
  if i = k then C else if i = j then B else A

noncomputable def axisFixedM (z : Int → K) (m : Int) (e : Nat)
    (j k : Fin d) (A B C : Fin n) (w : Fin d → Fin n) :=
  alphabetPoint K (fun _ => w k) w -
    powZ z m (-(e:Int)) * alphabetPoint K (axisMarked j k A B C) w

noncomputable def axisFixedG (z : Int → K) (m : Int) (h e : Nat)
    (j k : Fin d) (A B C : Fin n) (w : Fin d → Fin n) :=
  z (m^h) * alphabetPoint K (put (fun _ => B) j A) w +
    z (m^(e-h)) * alphabetPoint K (put (fun _ => C) k A) w

noncomputable def axisFixedZ (z : Int → K) (m : Int) (h e : Nat)
    (j k : Fin d) (A B C : Fin n) (w : Fin d → Fin n) :=
  axisFixedM z m e j k A B C w - axisFixedG z m h e j k A B C w

private theorem axisExtra (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) :
    ∃ L, (A::C::B::L).Nodup ∧ (∀ x, x ∈ A::C::B::L) ∧ L.length+3 = n := by
  obtain ⟨xs,nd,all,len⟩ := ordinaryList A
  have c := (List.mem_cons.mp (all C)).resolve_left ac.symm
  have b := (List.mem_erase_of_ne bc).mpr ((List.mem_cons.mp (all B)).resolve_left ab.symm)
  have p := (List.Perm.cons A ((List.Perm.cons C (Tabulate.permErase B _ b)).trans
    (Tabulate.permErase C _ c)))
  obtain ⟨size,mem,uniq⟩ := axisPermFacts p
  refine ⟨_,uniq nd,fun x => (mem x).mpr (all x),?_⟩
  simp only [List.length_cons] at size
  omega

/-- Use exponents e-h and h on k and j. Assign each additional diagonal
to one of the remaining slots. Neither Z nor G changes with the list. -/
theorem axisFixedSlices (hz : IntegerMap z) (hm : 2 ≤ m) (he : 2*h ≤ e)
    (jk : j ≠ k) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (len : slots.length = n-1) (hj : j ∈ slots) (hk : k ∈ slots) :
    Realizes slots (axisFixedZ z m h e j k A B C) ∧
    (∀ w, Multiple z (m^h) (axisFixedG z m h e j k A B C w)) := by
  obtain ⟨L,nd,all,size⟩ := axisExtra ab ac bc
  let R := (slots.erase k).erase j
  have hj' := (List.mem_erase_of_ne jk).mpr hj
  have perm : (k::j::R).Perm slots :=
    (List.Perm.cons k (Tabulate.permErase j _ hj')).trans (Tabulate.permErase k slots hk)
  have pad : R.length = L.length := by
    have same := (axisPermFacts perm).1
    simp only [List.length_cons] at same
    omega
  let y := axisMarked j k A B C
  let u := fun i => if i = k then e-h else h
  obtain ⟨Z,G,real,mult,err,eq⟩ := alphabetWeighted hz hm h u [k,j] (by simp [jk.symm])
    (by intro i _; dsimp [u]; split <;> omega) A y (alphabetPad L pad)
  have fixedG : G = axisFixedG z m h e j k A B C := by
    funext w
    rw [err,axisFixedG,addC]
    simp only [total,u,y,axisMarked,if_true,if_neg jk,addZ]
  subst G
  have cost : total u [k,j] = e := by simp [u,jk,total]; omega
  have mask : (fun i => if i ∈ [k,j] then y i else A) = y := by
    funext i
    by_cases ik : i = k
    · simp [ik]
    by_cases ij : i = j <;> simp [y,axisMarked,ik,ij]
  have labels : A :: ([k,j].map y ++ L) = A::C::B::L := by simp [y,axisMarked,jk]
  have fixedZ : Z = axisFixedZ z m h e j k A B C := by
    funext w
    specialize eq w
    rw [labels,cost,mask,uniqueSum _ nd _ (all (w k)) (fun x => alphabetPoint K (fun _ => x) w)
      (fun _ ne => if_neg (fun same => ne (congrFun same k).symm))] at eq
    rw [axisFixedZ,axisFixedM,← eq,addSub]
  rw [← fixedZ]
  exact ⟨real.reorder perm,mult⟩

/-- The marked word is the sole off-diagonal entry of M. Its one star
lands on k, so the other budgets impose no conditions. -/
theorem axisFixedWitness (hz : IntegerMap z) (hm : 2 ≤ m)
    (hd : 3 ≤ d) (hh : 1 ≤ h) (he : 2*h ≤ e) (budget : e ≤ a k)
    (jk : j ≠ k) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (len : slots.length = n-1) (hj : j ∈ slots) (hk : k ∈ slots) :
    let Z := axisFixedZ z m h e j k A B C
    AxisSupport z m a h C Z (axisFixedG z m h e j k A B C) ∧
      Realizes slots Z ∧ Minimum (n-1) Z := by
  obtain ⟨real,mult⟩ := axisFixedSlices hz hm he jk ab ac bc len hj hk
  let y := axisMarked j k A B C
  have yj : y j = B := by simp [y,axisMarked,jk]
  have yk : y k = C := if_pos rfl
  have ok : AxisSupport z m a h C (axisFixedZ z m h e j k A B C)
      (axisFixedG z m h e j k A B C) := by
    refine (axisSupport_words hd).mpr ⟨mult,?_,?_⟩
    · intro x
      have diff : (fun _ : Fin d => x) ≠ y := by
        intro eq
        rw [← eq] at yj yk
        exact bc (yj.symm.trans yk)
      rw [axisFixedZ,subAdd,axisFixedM,alphabetPoint,alphabetPoint,if_pos rfl,
        if_neg diff,mulZ,subZ]
    intro w i l ne live
    have off : w ≠ (fun _ => w k) := fun eq =>
      ne ((congrFun eq i).trans (congrFun eq l).symm)
    rw [axisFixedZ,subAdd,axisFixedM,alphabetPoint,if_neg off,alphabetPoint] at live ⊢
    have hit : w = y := Classical.byContradiction (fun miss =>
      live (by rw [if_neg miss,mulZ,subS]))
    subst w
    obtain ⟨x₀,x₁,x₂,n₁,n₂,n₃⟩ := threeAxes hd
    obtain ⟨i,ij,ik⟩ := twoOthers x₀ x₁ x₂ n₁ n₂ n₃ j k
    refine ⟨k,yk,?_,⟨i,j,ik,jk,?_⟩,?_⟩
    · intro u uk
      simp only [y,axisMarked,if_neg uk]
      split <;> assumption
    · simpa only [y,axisMarked,if_neg ik,if_neg ij,if_neg jk,if_true] using ab
    rw [if_pos rfl,mulO]
    exact Grid.sub hz (grid0 hz) (powZ_den hz hm (by omega))
  exact ⟨ok,real,len ▸ real.uses,profileLower hz hm hh hd (axisSupported ok)⟩

/-- In particular, use k once and j for all the remaining slices. -/
theorem axisFixedMinimum (hz : IntegerMap z) (hm : 2 ≤ m)
    (hd : 3 ≤ d) (hh : 1 ≤ h) (he : 2*h ≤ e) (budget : e ≤ a k)
    (jk : j ≠ k) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) :
    let Z := axisFixedZ z m h e j k A B C
    AxisSupport z m a h C Z (axisFixedG z m h e j k A B C) ∧
      Realizes (k :: List.replicate (n-2) j) Z ∧ Minimum (n-1) Z := by
  exact axisFixedWitness hz hm hd hh he budget jk ab ac bc
    (by rw [List.length_cons,List.length_replicate]; omega)
    (List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨by omega,rfl⟩))
    (List.mem_cons_self ..)

/-- The uncorrected lift has full rank. Opposite rescalings at the
same letter preserve the diagonal and make the one marked entry integral
and divisible by m. No integrality of the slices is required. -/
theorem axisFixedFull (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 3 ≤ d)
    (jk : j ≠ k) (bc : B ≠ C) :
    Minimum n (axisFixedM z m e j k A B C) := by
  let y := axisMarked j k A B C
  have yj : y j = B := by simp [y,axisMarked,jk]
  have yk : y k = C := if_pos rfl
  let u (x : Fin n) := if x = B then powZ z m (e+1:Int) else 1
  let v (x : Fin n) := if x = B then powZ z m (-(e+1:Int)) else 1
  let T := fun w => v (w k) * (u (w j) * axisFixedM z m e j k A B C w)
  refine ⟨alongRows hd _,?_⟩
  intro r rep
  have axes (i : Fin d) : ∃ l, l ≠ i := by
    by_cases eq : j = i
    · exact ⟨k,eq ▸ jk.symm⟩
    exact ⟨j,eq⟩
  rw [← indices_len n]
  refine (modularMinimum (T:=T) j axes hz hm (indices n) (indices_nd _) indices_mem ?_ ?_).2 r
    ((rep.scale j u).scale k v)
  · intro x
    have diff : (fun _ : Fin d => x) ≠ y := fun eq =>
      bc ((yj.symm.trans (congrFun eq j).symm).trans ((congrFun eq k).trans yk))
    refine ⟨0,?_⟩
    simp only [T,axisFixedM,alphabetPoint,if_true,if_neg diff,mulZ,subZ,mulO,Int.mul_zero,hz.zero]
    by_cases eq : x = B
    · rw [show v x = _ from if_pos eq,show u x = _ from if_pos eq,powZ_mul hz hm,
        show -(e+1:Int)+(e+1)=0 by omega,powZ_zero hz hm,subS]
    simp [u,v,eq,mulO,subS]
  intro w i l ne
  have off : w ≠ (fun _ => w k) := fun eq => ne ((congrFun eq i).trans (congrFun eq l).symm)
  dsimp only [T,axisFixedM,alphabetPoint]
  rw [if_neg off]
  by_cases hit : w = y
  · rw [if_pos hit,hit,yj,yk]
    refine ⟨0-1,?_⟩
    rw [show v C = _ from if_neg bc.symm,show u B = _ from if_pos rfl,mulC 1,mulO,mulO,
      distS,mulZ,powZ_mul hz hm,show (e+1:Int)+ -(e:Int) = (1:Nat) by omega,powZ_nat hz hm,
      Int.mul_sub,Int.mul_zero,Int.mul_one,hz.sub,hz.zero,Int.pow_succ,Int.pow_zero,Int.one_mul]
  exact ⟨0,by rw [if_neg hit,mulZ,subS,mulZ,mulZ,Int.mul_zero,hz.zero]⟩

/-- The same observed tensor M admits two lifts, even with explicit
entrywise congruence after clearing denominators. Their exact ranks differ. -/
theorem axisSameResidue (hz : IntegerMap z) (hm : 2 ≤ m)
    (hd : 3 ≤ d) (hh : 1 ≤ h) (he : 2*h ≤ e) (budget : e ≤ a k)
    (jk : j ≠ k) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) :
    let M := axisFixedM z m e j k A B C
    let Z := axisFixedZ z m h e j k A B C
    AxisSupport z m a h C M (fun _ => 0) ∧ AxisSupport z m a h C Z (axisFixedG z m h e j k A B C) ∧
      Minimum n M ∧ Minimum (n-1) Z ∧
      ∀ w, Multiple z (m^(e+h)) (z (m^e) * (M w - Z w)) := by
  obtain ⟨ok,_,rank⟩ := axisFixedMinimum hz hm hd hh he budget jk ab ac bc
  refine ⟨⟨fun _ => ⟨0,by rw [Int.mul_zero,hz.zero]⟩,?_⟩,ok,axisFixedFull hz hm hd jk bc,rank,?_⟩
  · simpa only [axisFixedZ,subAdd,addZ] using ok.2
  intro w
  obtain ⟨q,hq⟩ := ok.1 w
  exact ⟨q,by rw [axisFixedZ,subSub,hq,← hz.mul,intPowerAdd,Int.mul_assoc]⟩

end Layer
