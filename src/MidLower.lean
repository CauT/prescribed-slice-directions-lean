import MidPair

/-! The all-star output fixes the full list of pivots. A second contraction
adds the extremal charges, with the same lower bound in both alternatives. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d h b : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int}
variable {s : Scale K} {a : Fin d → Nat} {c : X} {T : Tensor (Fin d) X K}
variable {l : List X} {bs : List (Piece (Fin d) X K)}
variable {B : Bench s (axisBudget a) h c T bs l (indices d)}
variable {S : List (Fin d)} {y : Fin d → X}
variable (p : Pick B S y)
variable (off : ∀ v, ∀ i j, v i ≠ v j → ¬ Solo c v → Level s b (T v))
variable (bh : b ≤ h) (full : l.length ≤ S.length) {w : Fin d} (miss : w ∉ S)
variable {i : Fin d} (hi : i ∈ S)

include p off bh full miss in
theorem midTop {L : Nat} (many : 2 ≤ S.length) (least : ∀ k ∈ S, L ≤ a k)
    (cap : ∀ k ∈ S, a k ≤ h) {u : Fin d} (hu : u ∈ S) :
    Level s ((S.length:Int)*h - total a S + L + a u + b - h)
      (prod (fun k => B.S k (y k)) S) := by
  have pair : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ L + a u ≤ a i + a j ∧
      Level s ((b:Int) + h +
        ((((S.erase i).erase j).length:Int)*h - total a ((S.erase i).erase j)))
        (prod (fun k => B.S k (y k)) S) := by
    by_cases ex : ∃ j ∈ S, Level s h (B.S j (y j))
    · obtain ⟨j,hj,high⟩ := ex
      obtain ⟨i,hi,ij,le⟩ : ∃ i ∈ S, i ≠ j ∧ L + a u ≤ a i + a j := by
        by_cases uj : u = j
        · subst j
          obtain ⟨r,hr,t,ht,rt⟩ := graphSlotsPair p.nd many
          by_cases ru : r = u
          · subst r; exact ⟨t,ht,rt.symm,Nat.add_le_add_right (least t ht) _⟩
          exact ⟨r,hr,ru,Nat.add_le_add_right (least r hr) _⟩
        exact ⟨u,hu,uj,by have := least j hj; omega⟩
      exact ⟨i,hi,j,hj,ij,le,midHeavy p off bh full miss hi (cap _ hi) hj ij high⟩
    obtain ⟨j,hj,uj,cost⟩ := midLight p off bh full miss hu (cap _ hu)
      (fun k hk n => ex ⟨k,hk,n⟩)
    refine ⟨u,hu,j,hj,uj,by have := least j hj; omega,?_⟩
    have sub : j ∈ S.erase u := p.nd.mem_erase_iff.mpr ⟨uj.symm,hj⟩
    let f := fun k => B.S k (y k)
    have split : prod f S = f u * (f j * prod f ((S.erase u).erase j)) := by
      rw [← prodPerm f (Tabulate.permErase u S hu),prod,
        ← prodPerm f (Tabulate.permErase j (S.erase u) sub),prod]
    rw [split,← mulA]
    exact cost.mul (signedBound s h a f _ (fun k hk =>
      midRaw p k (List.mem_of_mem_erase (List.mem_of_mem_erase hk))))
  obtain ⟨i,hi,j,hj,ij,le,bound⟩ := pair
  have sub : j ∈ S.erase i := p.nd.mem_erase_iff.mpr ⟨ij.symm,hj⟩
  have size : S.length = ((S.erase i).erase j).length + 2 := by
    rw [List.length_erase_of_mem sub,List.length_erase_of_mem hi]; omega
  apply bound.down
  rw [size,Int.natCast_add,Int.add_mul,graphPeelTotal a p.nd hi hj ij]
  omega

theorem midDeltaSum (a : Fin d → Nat) (S : List (Fin d)) (cap : ∀ k ∈ S, a k ≤ h) :
    total (fun k => h - a k) S + total a S = S.length*h := by
  induction S with
  | nil => simp [total]
  | cons i S ih =>
    have le := cap i (by simp)
    have tt := ih (fun j hj => cap j (List.mem_cons_of_mem i hj))
    rw [total,total,List.length_cons,Nat.succ_mul]
    omega

variable {slots : List (Fin d)} {r : Fin d}
variable {c : Fin d} {Z G : Tensor (Fin d) (Fin d) K}

theorem midNecessary (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 4 ≤ d)
    (hb : 1 ≤ b) (bh : b ≤ h) (nd : slots.Nodup) (len : slots.length = d-1)
    (out : w ∉ slots) (hl : r ∈ slots) (least : ∀ i ∈ slots, a r ≤ a i)
    (cap : axisMax a slots ≤ h) (ok : MidSupport z m a b h c Z G) (real : Realizes slots Z) :
    (d-1)*h - total a slots + (a r + axisMax a slots + b - h) ≤ a w := by
  obtain ⟨ps,rfl,rep⟩ := real
  have enough : ps.length ≤ d-1 := by rw [List.length_map] at len; omega
  obtain ⟨_,s,rfl,rfl,xs,lx,⟨D⟩⟩ := setup hz hm (by omega) (by omega)
    (ok.valid hz (by omega)) rep enough
  obtain ⟨S,v,sel⟩ := D.pick
  have off := ok.off bh
  have sub (k) (hk : k ∈ S) := D.used (sel.piv k hk)
  have cap' := axisMax_le.mp cap
  have reg (k) (hk : k ∈ S) : Level s 0 (D.S k (v k)) :=
    (midRaw sel k hk).down (by have := cap' k (sub k hk); omega)
  have size : S.length = d-1 := by
    have le := sel.bound
    apply Nat.le_antisymm (by omega)
    apply Nat.le_of_not_lt
    intro few
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ sel.non
    have vc : v w = c := Classical.byContradiction fun n => out (sub w ((sel.ord w).mpr n))
    have ne : v i ≠ v w := vc.symm ▸ (sel.ord i).mp hi
    have ns : ¬ Solo c v := by
      rintro ⟨k,_,away⟩
      have uniq := indices_nd d
      have bound := Strip.count (ys:=S) (uniq.erase k) (fun j hj =>
        (sel.ord j).mpr (away j (uniq.mem_erase_iff.mp hj).1))
      rw [List.length_erase_of_mem (indices_mem _),indices_len] at bound
      omega
    exact sel.small (((off v i w ne ns).times (levelProd _ _ reg)).down (by omega))
  have miss : w ∉ S := fun e => out (sub w e)
  have same (k) := Iff.intro (sub k) (listFull _ _ sel.nd (by omega) sub k)
  have sum := graphPermTotal a sel.nd nd same
  have over := midDeltaSum a _ cap'
  rw [len] at over
  obtain ⟨u,hu,top⟩ := axisMax_mem a (List.ne_nil_of_mem hl)
  have upper := midTop sel off bh (by omega) miss (by omega)
    (fun k hk => least k (sub k hk)) (fun k hk => cap' k (sub k hk)) ((same u).mpr hu)
  have lower := signedBound s h a _ S (midRaw sel)
  have budget := sel.cost
  have eq : (fun k => k ∈ S) = (fun k => k ≠ w) := by
    funext k
    exact propext ⟨fun mem e => miss (e ▸ mem),
      Pure.cornerSet sel.nd miss (by omega) (fun _ => graphLength) k⟩
  rw [eq,show axisBudget a (· ≠ w) = a w from axisOne a w] at budget
  rw [sum,size,top,← Int.natCast_mul] at upper
  rw [sum,size,← Int.natCast_mul] at lower
  apply Nat.le_of_not_lt
  intro bad
  by_cases le : a r + axisMax a (ps.map Piece.axis) + b ≤ h
  · exact budget (lower.down (by omega))
  exact budget (upper.down (by omega))

end Layer
