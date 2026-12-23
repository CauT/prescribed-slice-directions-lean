import MidLower
import MidBuild

/-! Exact threshold for intermediate divisibility. The receiving exponent
is not capped at h. Every other active row has exactly its deficit. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d h b : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int}
variable {a : Fin d → Nat} {slots : List (Fin d)} {w l : Fin d}

private theorem midCharges {A L U V W : Nat}
    (cost : V + h - (L + A) + (L + U + b - h) ≤ W) :
    max ((h:Int)-L) ((U:Int)+b) + ((V:Int)-A) ≤ (W:Int) := by
  omega

private theorem midEdge {U L x : Nat} {p : Int} (cap : x ≤ U) (low : (h:Int) - x ≤ p) :
    (h:Int)+b ≤ p + max ((h:Int)-L) ((U:Int)+b) := by
  omega

theorem midSufficient (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 4 ≤ d) (bh : b ≤ h)
    (nd : slots.Nodup) (len : slots.length = d-1) (out : w ∉ slots) (hl : l ∈ slots)
    (c : Fin d)
    (cost : (d-1)*h - total a slots + (a l + axisMax a slots + b - h) ≤ a w) :
    ∃ Z G : Tensor (Fin d) (Fin d) K, MidSupport z m a b h c Z G ∧ Realizes slots Z := by
  obtain ⟨labels,o,ln,all,rfl⟩ := chooseOwner (Nat.le_trans (by decide : 3 ≤ 4) hd) c len
  obtain ⟨x,xc,place⟩ := Pure.chooseRows ln o
  let S := (labels.map o).erase l
  obtain ⟨sz,mem,uniq⟩ := axisPermFacts (Tabulate.permErase l (labels.map o) hl)
  have un : (l::S).Nodup := uniq nd
  have ns := (List.nodup_cons.mp un).2
  have size : (l::S).length + 1 = d := by
    dsimp only [S]
    rw [sz,len]; exact Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 4) hd)
  have many : 2 ≤ S.length := by
    have lower : 4 ≤ (l::S).length + 1 := size.symm ▸ hd
    exact Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ lower)
  obtain ⟨j,hj,k,hk,jk⟩ := graphSlotsPair ns many
  have jl : j ≠ l := (nd.mem_erase_iff.mp hj).1
  have kl : k ≠ l := (nd.mem_erase_iff.mp hk).1
  have jmem : j ∈ l::S := List.mem_cons_of_mem _ hj
  have kmem : k ∈ l::S := List.mem_cons_of_mem _ hk
  have lmem : l ∈ l::S := List.mem_cons_self ..
  have inject {r v} (hr : r ∈ l::S) (hv : v ∈ l::S) (e : x r = x v) : r = v :=
    (place r ((mem r).mp hr)).symm.trans ((congrArg o e).trans (place v ((mem v).mp hv)))
  let U := axisMax a (labels.map o)
  let t := fun i => if i = l then max ((h:Int)-a l) ((U:Int)+b) else (h:Int)-a i
  let f := fun i v => (i = l ∧ ∃ r ∈ S, v = x r) ∨ (i = j ∧ v = x l)
  have pair : Pure.Separated (l::S) x f := by
    refine ⟨j,jmem,k,kmem,?_⟩
    intro v left right
    have vk : v = x k := right.resolve_right fun e =>
      e.elim (fun q => kl q.1) (fun q => jk q.1.symm)
    rcases left with vj | ⟨eq,_⟩ | ⟨_,vl⟩
    · exact jk (inject jmem kmem (vj.symm.trans vk))
    · exact jl eq
    exact kl (inject kmem lmem (vk.symm.trans vl))
  have tl : t l = max ((h:Int)-a l) ((U:Int)+b) := if_pos rfl
  have low (i) : (h:Int)-a i ≤ t i := by
    by_cases eq : i = l
    · rw [eq,tl]; exact Int.le_max_left _ _
    rw [show t i = (h:Int)-a i from if_neg eq]; exact Int.le_refl _
  have bound : total t (l::S) ≤ (a w:Int) := by
    have tail := Pure.signedTotal (S:=S) h a t (fun i hi => if_neg (nd.mem_erase_iff.mp hi).1)
    rw [total,tl,tail]
    rw [← len,graphRemove a nd hl,← sz,List.length_cons,Nat.succ_mul] at cost
    exact midCharges cost
  have big (i) (hi : i ∈ l::S) : (h:Int)+b ≤ t i + t l := by
    have le : a i ≤ U := axisMax_le.mp (Nat.le_refl _) i ((mem i).mp hi)
    rw [tl]; exact midEdge le (low i)
  have link (i) (hi : i ∈ l::S) :
      ∃ r ∈ l::S, i ≠ r ∧ f r (x i) ∧ (h:Int)+b ≤ t i + t r := by
    by_cases il : i = l
    · subst i; exact ⟨j,jmem,jl.symm,.inr ⟨rfl,rfl⟩,by rw [Int.add_comm (t l)]; exact big _ jmem⟩
    exact ⟨l,lmem,il,.inl ⟨rfl,i,(List.mem_cons.mp hi).resolve_left il,rfl⟩,big _ hi⟩
  obtain ⟨v,r,p,vr,vp,rp⟩ := threeAxes (Nat.le_trans (by decide : 3 ≤ 4) hd)
  have miss : w ∉ l::S := fun e => out ((mem w).mp e)
  have full := Pure.cornerSet un miss size
    (fun _ => graphLength)
  obtain ⟨R,span⟩ := midBuild hz hm (twoOthers v r p vr vp rp) bh un
    (fun i hi => xc i ((mem i).mp hi)) (fun i hi => place i ((mem i).mp hi))
    miss full bound pair (fun i _ => low i) link
  exact midFinish hz labels ln all ⟨0,Nat.lt_of_lt_of_le (by decide : 0 < 4) hd⟩ span

/-- Positive divisibility on multi-star words, with one missing axis and
all active caps at most h. The omitted cap is unrestricted. -/
theorem midDirections (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 4 ≤ d)
    (hb : 1 ≤ b) (bh : b ≤ h) (nd : slots.Nodup) (len : slots.length = d-1)
    (out : w ∉ slots) (hl : l ∈ slots) (least : ∀ i ∈ slots, a l ≤ a i)
    (cap : axisMax a slots ≤ h) (c : Fin d) :
    (∃ Z G : Tensor (Fin d) (Fin d) K, MidSupport z m a b h c Z G ∧ Realizes slots Z) ↔
      (d-1)*h - total a slots + (a l + axisMax a slots + b - h) ≤ a w :=
  ⟨fun ⟨_,_,ok,real⟩ => midNecessary hz hm hd hb bh nd len out hl least cap ok real,
   midSufficient hz hm hd bh nd len out hl c⟩

end Layer
