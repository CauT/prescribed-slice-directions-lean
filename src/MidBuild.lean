import MidSpan

/-! For a directed edge i → j the receiving row is scaled by m^(t_i-h).
Its double-star coefficient has exponent t_i + t_j - h. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d h b : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int}
variable {a : A → Nat} {c : X} {o : X → A} {R : X → X → K}
variable {w : A → X} {u v : K} {T : Tensor A X K}

variable {i j : A} {x y : X}

theorem midTip (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A)
    {t r : Int} {g : X → Prop} (ij : i ≠ j) (xc : x ≠ c) (yc : y ≠ c) (xy : x ≠ y)
    (hit : g x) (ok : (h:Int) - a i ≤ t) (edge : (h:Int) + b ≤ t + r)
    (sj : SpanRow (MidPay z m a b h c) c o R j (stem z m h c y (powZ z m r) g)) :
    MidCan z m a b h c o R (tip c x i (powZ z m t)) := by
  obtain ⟨L,li,lg,lx,lc⟩ := SpanRow.scaled hz hm t ok yc xy xc sj
  rw [if_pos hit] at lx
  have zero : SpanRow (MidPay z m a b h c) c o R i (fun _ => 0) := by
    intro q _
    exact .pay fun _ => by rw [mulC,mulZ]; exact midZero hz
  apply SliceSpan.cancelPair (midZero hz) (MidPay.sub hz) ij xc li zero lx
  · intro v wi wjx rest wj
    exact ⟨Pure.payTip ha ij xc wi wjx rest wj (lg _ wj),
      fun no => False.elim (no (freeTip ha ij xc wi wjx rest))⟩
  · exact fun _ _ _ => midZero hz
  intro v wi wj rest
  have wjx : v j ≠ x := fun e => xc (e.symm.trans wj)
  refine ⟨Pure.payMulti hz ?_,fun no => False.elim (no (freeTip ha ij xc wi wjx rest))⟩
  obtain ⟨n,hn⟩ := powZ_mult hz hm (show (b:Int) ≤ t-h+r by omega)
  rw [subZ,lc,powZ_mul hz hm]
  exact ⟨0-n,by rw [Int.mul_sub,Int.mul_zero,hz.sub,hz.zero,hn]⟩

variable {S : List A} {x : A → X} {t : A → Int} {f : A → X → Prop} {w : A}

theorem midBuild (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A) (bh : b ≤ h)
    (nd : S.Nodup) (xc : ∀ i ∈ S, x i ≠ c) (place : ∀ i ∈ S, o (x i) = i)
    (out : w ∉ S) (full : ∀ i, i ≠ w → i ∈ S) (cost : total t S ≤ (a w:Int))
    (pair : Pure.Separated S x f) (low : ∀ i ∈ S, (h:Int)-a i ≤ t i)
    (link : ∀ i ∈ S, ∃ j ∈ S, i ≠ j ∧ f j (x i) ∧ (h:Int)+b ≤ t i + t j) :
    ∃ R, ∀ u, MidCan z m a b h c o R (atom u) := by
  apply SliceSpan.seeds (f:=f) hz (midZero hz) (midMulti hz bh)
    (fun i => powZ z m (t i)) xc place c 0 (fun _ => False) xc
  intro R act _
  refine ⟨?_,?_,fun e => False.elim (e rfl)⟩
  · have pay : MidCan z m a b h c o R (pack c S (Pure.liftRow z m h c x t f)) :=
      midEmbed bh (Pure.liftPayOf hz hm nd xc out full cost pair)
    have cut := telescopePackWith (MidCan z m a b h c o R)
      (Q:=Pure.liftRow z m h c x t f) (V:=fun _ v => if v = c then 1 else 0)
      (c:=c) (.pay fun _ => midZero hz) SliceSpan.add nd (by
        intro i hi
        simp only [Pure.liftRow_eq hz hm (xc i hi)]
        exact (act i hi).scale _)
    rw [Pure.starPack c nd] at cut
    simpa only [peel] using pay.sub cut
  intro i hi
  obtain ⟨j,hj,ij,hit,edge⟩ := link i hi
  have xy : x i ≠ x j := fun e => ij ((place i hi).symm.trans ((congrArg o e).trans (place j hj)))
  exact midTip hz hm ha ij (xc i hi) (xc j hj) xy hit (low i hi) edge (act j hj)

end Layer
