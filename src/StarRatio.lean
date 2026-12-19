import StarBase

/-! Either a coefficient can be inverted, or it can be absorbed into the
error set. Both choices preserve all previous safe scalars. -/
namespace Star
open Diagonal Diagonal.Laws
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]

theorem ratioChoice {E : K → Prop} (e : Noise E) (x : K) (sx : Safe E x) :
    ∃ F, Noise F ∧ Extends E F ∧ (F x ∨ ∃ a, Safe F a ∧ a * x = 1) := by
  by_cases z : x = 0
  · exact ⟨E,e,.refl _,.inl (z.symm ▸ e.zero)⟩
  obtain ⟨y,hy⟩ := divide x 1 z
  by_cases bad : Adjoin E y 1
  case neg =>
    exact ⟨Adjoin E y,Adjoin.closed e bad,Adjoin.ext ..,.inr ⟨y,Adjoin.byX e,hy.symm⟩⟩
  -- Clearing denominators in the relation for one makes some power of x small.
  obtain ⟨n,hn⟩ := bad
  have small {k : Nat} {v : K} (h : Span E x k v) : E v := by
    induction k generalizing v with
    | zero => exact h
    | succ k ih =>
      obtain ⟨a,b,ha,hb,rfl⟩ := h
      exact e.add ha (sx _ (ih hb))
  have power := small (Span.reverse e ((mulC x y).trans hy.symm) hn)
  -- Extend E by the multiples of x with safe coefficients.
  let F := fun u : K => ∃ b, Safe E b ∧ E (u - x*b)
  have lift (u) (hu : E u) : F u :=
    ⟨0,fun t _ => by rw [mulC,mulZ]; exact e.zero, by rw [mulZ,subZ]; exact hu⟩
  have keep (a) (sa : Safe E a) : Safe F a := by
    rintro u ⟨b,sb,hb⟩
    exact ⟨a*b,sa.mul sb,by rw [swap x a,← distS]; exact sa _ hb⟩
  have proper : ¬ F 1 := by
    rintro ⟨b,sb,hb⟩
    have safePow (k) : Safe E (shift x k 1) := by
      induction k with
      | zero => exact safeOne _
      | succ k ih => exact sx.mul ih
    -- From 1 - xb in E, descend using x^k = x^k(1 - xb) + b x^(k+1).
    apply e.proper
    clear hn
    induction n with
    | zero => exact power
    | succ n ih =>
      have h := e.add (safePow n _ hb) (sb _ power)
      rw [shift,distS,mulO,← mulA b x,mulC b x,mulC (x*b),subAdd] at h
      exact ih h
  have plus {a b} (sa : Safe E a) (sb : Safe E b) : Safe E (a+b) := by
    intro t ht
    rw [mulC,dist,mulC t a,mulC t b]
    exact e.add (sa _ ht) (sb _ ht)
  have add {u v} : F u → F v → F (u+v) := by
    rintro ⟨a,sa,ha⟩ ⟨b,sb,hb⟩
    exact ⟨a+b,plus sa sb,by rw [dist,cross]; exact e.add ha hb⟩
  refine ⟨F,⟨lift _ e.zero,proper,add,?_,?_⟩,⟨lift,keep⟩,
    .inl ⟨1,safeOne _,by rw [mulO,subS]; exact e.zero⟩⟩
  · intro u v hu hv
    have neg : Safe E ((0:K)-1) := by
      intro t ht
      rw [mulC,distS,mulZ,mulO]
      exact e.sub e.zero ht
    have diff := add hu (keep _ neg _ hv)
    rwa [mulC _ v,distS,mulZ,mulO,← subZ u,← cross,addZ,addC 0 v,addZ] at diff
  · rintro u v ⟨a,sa,ha⟩ hv
    have su := plus (a:=u-x*a) (fun _ h => e.mul ha h) (sx.mul sa)
    rw [subAdd] at su
    exact keep _ su _ hv

end Star
