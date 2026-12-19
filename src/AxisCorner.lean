import AxisCornerRow
import AxisCornerPair
import AxisSeeds

/-! A single unused axis. In C1 each pivot charge pays for itself.
In C2 and C3 the receiving axis has exponent h + u. When u = h
the opposite row cancels the double star exactly. When all sending
budgets are at most u the double star is already divisible by m^h. -/
namespace Layer.Pure
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat} {c : X}
variable {a : A → Nat} {o : X → A} {R : X → X → K}
variable {S : List A} {x : A → X} {t : A → Int} {f : A → X → Prop} {b : A}

theorem cornerAtom (hz : IntegerMap z) (hm : 2 ≤ m) (nd : S.Nodup)
    (xc : ∀ i ∈ S, x i ≠ c) (act : Active z m a h c o R S x t f)
    (pay : Can z m a h c o R (pack c S (liftRow z m h c x t f))) :
    Can z m a h c o R (atom c) := by
  have step : ∀ i ∈ S, Inside z m a h c o R i
      (fun v => liftRow z m h c x t f i v - (if v = c then 1 else 0)) := by
    intro i hi
    simp only [liftRow_eq hz hm (xc i hi)]
    exact (act i hi).scale _
  have cut := telescopePack hz nd (Q:=liftRow z m h c x t f)
    (V:=fun _ v => if v = c then 1 else 0) step
  rw [starPack c nd] at cut
  exact pay.peel cut

private theorem divisibleTip (hz : IntegerMap z) (hm : 2 ≤ m)
    (x : X) (i : A) {t : Int} (le : (h:Int) ≤ t) :
    Can z m a h c o R (tip c x i (powZ z m t)) := by
  apply SliceSpan.pay
  intro w
  unfold tip
  split
  · exact Pay.sub hz (payZero hz) (payMulti hz (powZ_mult hz hm le))
  exact payZero hz

theorem cornerTip (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A)
    {i j : A} {x y : X} {u : Nat} {g : X → Prop}
    (ij : i ≠ j) (xc : x ≠ c) (yc : y ≠ c) (xy : x ≠ y) (hit : g x)
    (si : Inside z m a h c o R i
      (stem z m h c x (powZ z m ((h:Int)-a i)) (fun _ => False)))
    (sj : Inside z m a h c o R j
      (stem z m h c y (powZ z m ((h:Int)+u)) g))
    (branch : u = h ∨ a i ≤ u) :
    Can z m a h c o R (tip c x i (powZ z m ((h:Int)-a i))) := by
  obtain ⟨L,li,lg,lx,lc⟩ := scaledHit hz hm ((h:Int)-a i) (i:=i) (by omega) yc xy xc sj
  rw [if_pos hit] at lx
  rw [powZ_mul hz hm] at lc
  rcases branch with e|le
  · subst u
    refine pairedTip hz ha ij xc li (si.scale (powZ z m h)) lx ?_ lg ?_ ?_
    · rw [stem,if_pos rfl,mulO]
      exact powZ_mult hz hm (by omega)
    · intro v vc
      rw [stem,if_neg vc,if_neg (show ¬False from id)]
      split
      · rw [mulO]
        exact powZ_den hz hm (by omega)
      rw [mulZ]; exact grid0 hz
    · rw [lc,stem,if_neg xc.symm,if_pos rfl,distS,mulZ,powZ_mul hz hm,
          show (h:Int)-a i-h+(h+h) = h+(h-a i) by omega,subS]
      exact ⟨0,by rw [Int.mul_zero,hz.zero]⟩
  · apply pairedTip hz ha ij xc li (Inside.zero hz i) lx
      ⟨0,by rw [Int.mul_zero,hz.zero]⟩ lg (fun _ _ => grid0 hz)
    rw [lc,subZ]
    obtain ⟨k,hk⟩ := powZ_mult hz hm
      (show (h:Int) ≤ (h:Int)-a i-h+(h+u) by omega)
    exact ⟨0-k, by rw [Int.mul_sub,Int.mul_zero,hz.sub,hz.zero,hk]⟩

theorem chooseRows {labels : List X} (ln : (c::labels).Nodup) (o : X → A) :
    ∃ x : A → X, (∀ i ∈ labels.map o, x i ≠ c) ∧ ∀ i ∈ labels.map o, o (x i) = i := by
  have choose (i : A) : ∃ y, i ∈ labels.map o → y ≠ c ∧ o y = i := by
    by_cases hi : i ∈ labels.map o
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
      exact ⟨u,fun _ => ⟨fun e => (List.nodup_cons.mp ln).1 (e ▸ hu),rfl⟩⟩
    exact ⟨c,fun e => False.elim (hi e)⟩
  exact ⟨fun i => Classical.choose (choose i),
    fun i hi => (Classical.choose_spec (choose i) hi).1,
    fun i hi => (Classical.choose_spec (choose i) hi).2⟩

private theorem flatCorner (hz : IntegerMap z) (hm : 2 ≤ m)
    (nd : S.Nodup) (xc : ∀ i ∈ S, x i ≠ c) (place : ∀ i ∈ S, o (x i) = i)
    (out : b ∉ S) (full : ∀ i, i ≠ b → i ∈ S) (many : 2 ≤ S.length)
    (cost : S.length*h ≤ a b) : Sound z m a h c o := by
  let t := fun _ : A => (h:Int)
  let f := fun _ : A => fun _ : X => False
  obtain ⟨i,hi,j,hj,ij⟩ := graphSlotsPair nd many
  have budget : total t S ≤ (a b:Int) := by
    have ee : total t S = (↑(S.length*h):Int) := by
      rw [signedTotal h (fun _ => 0) t (fun k _ => by simp [t]),graphConstTotal]
      simp
    omega
  apply buildSeeds (t:=t) (f:=f) hz xc place c 0 (fun _ => False) xc
  intro R act _
  refine ⟨cornerAtom hz hm nd xc act ?_,fun l _ => divisibleTip hz hm _ _ (Int.le_refl _),
    fun e => False.elim (e rfl)⟩
  exact liftPay hz hm nd xc place out full budget ⟨i,hi,j,hj,ij,fun _ e => e,fun _ e => e⟩

theorem shiftedCorner (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A)
    {j : A} {u : Nat}
    (nd : (j::S).Nodup) (xc : ∀ i ∈ j::S, x i ≠ c) (place : ∀ i ∈ j::S, o (x i) = i)
    (out : b ∉ j::S) (full : ∀ i, i ≠ b → i ∈ j::S) (many : 2 ≤ S.length)
    (branch : u = h ∨ ∀ i ∈ S, a i ≤ u)
    (cost : (j::S).length*h + u ≤ total a S + a b) : Sound z m a h c o := by
  obtain ⟨js,ns⟩ := List.nodup_cons.mp nd
  have mem (i) (hi : i ∈ S) := List.mem_cons_of_mem j hi
  have diff (i) (hi : i ∈ S) : i ≠ j := fun e => js (e ▸ hi)
  let t := fun i => if i = j then (h:Int)+u else (h:Int)-a i
  let f := fun i v => i = j ∧ ∃ k ∈ S, x k = v
  have small (i) (hi : i ∈ S) : t i = (h:Int)-a i := if_neg (diff i hi)
  have silent (i) (hi : i ∈ S) : f i = (fun _ => False) :=
    funext fun _ => propext ⟨fun v => diff i hi v.1,fun e => False.elim e⟩
  have big : t j = (h:Int)+u := if_pos rfl
  have budget : total t (j::S) ≤ (a b:Int) := by
    rw [total,big,signedTotal h a t small]
    rw [List.length_cons,Nat.succ_mul] at cost
    omega
  apply buildSeeds (t:=t) (f:=f) hz xc place c 0 (fun _ => False) xc
  intro R act _
  refine ⟨cornerAtom hz hm nd xc act ?_,?_,fun e => False.elim (e rfl)⟩
  · obtain ⟨i,hi,k,hk,ne⟩ := graphSlotsPair ns many
    exact liftPay hz hm nd xc place out full budget
      ⟨i,mem _ hi,k,mem _ hk,ne,fun _ e => diff i hi e.1,fun _ e => diff k hk e.1⟩
  intro i hi
  have main := act i hi
  have hj : j ∈ j::S := List.mem_cons_self ..
  have recv := act j hj
  rw [big] at recv
  by_cases eq : i = j
  · subst i
    exact divisibleTip hz hm _ _ (by omega)
  have sub := (List.mem_cons.mp hi).resolve_left eq
  rw [small i sub,silent i sub] at main
  rw [small i sub]
  have ne : x i ≠ x j := fun e => eq ((place i hi).symm.trans ((congrArg o e).trans (place j hj)))
  exact cornerTip hz hm ha eq (xc i hi) (xc j hj) ne ⟨rfl,i,sub,rfl⟩ main recv
    (branch.imp_right (fun all => all i sub))

theorem buildCorner {a : Fin d → Nat} {c : Fin n} {labels : List (Fin n)}
    {o : Fin n → Fin d} (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 3 ≤ d)
    (ln : (c::labels).Nodup) (corner : AxisCorner a h (labels.map o)) :
    Sound z m a h c o := by
  obtain ⟨x,xc,place⟩ := chooseRows ln o
  obtain ⟨nd,size,b,out,case⟩ := corner
  have full := cornerSet nd out size (fun _ p => graphLength p)
  rcases case with cost|⟨four,j,_,S,order,u,_,branch,cost⟩
  · exact flatCorner hz hm nd xc place out full (by omega) cost
  obtain ⟨i,k,l,ik,il,kl⟩ := threeAxes hd
  obtain ⟨length,mem,uniq⟩ := axisPermFacts order
  rw [← length] at cost
  have many : 2 ≤ S.length := by rw [List.length_cons] at length; omega
  exact shiftedCorner hz hm (twoOthers i k l ik il kl) (uniq nd)
    (fun v hv => xc v ((mem v).mp hv)) (fun v hv => place v ((mem v).mp hv))
    (fun e => out ((mem b).mp e)) (fun v ne => (mem v).mpr (full v ne)) many branch cost

end Layer.Pure
