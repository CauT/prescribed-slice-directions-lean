import LayerSpec
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat}

def TopRing (E : K → Prop) := ∀ F, Noise F → Extends E F → F = E

private def unionE (C : (K → Prop) → Prop) (x : K) := ∃ E, C E ∧ E x
private def Chain (C : (K → Prop) → Prop) :=
  ∀ X, C X → ∀ Y, C Y → Extends X Y ∨ Extends Y X

variable {C : (K → Prop) → Prop} {E : K → Prop}
omit [Laws K] [Add K] [Sub K] [OfNat K 0] [OfNat K 1] in
private theorem subU (ch : Chain C) (h : C E) : Extends E (unionE C) := by
  refine ⟨fun _ e => ⟨E,h,e⟩, ?_⟩
  rintro x sx y ⟨F,hf,fy⟩
  rcases ch E h F hf with l|r
  · exact ⟨F,hf,l.2 x sx y fy⟩
  · exact ⟨E,h,sx y (r.1 _ fy)⟩


private def subP {Y : Type} (a b : Y → Prop) := ∀ i, a i → b i
private def merge {Y : Type} (c : (Y → Prop) → Prop) (i : Y) := ∃ a, c a ∧ a i

private inductive Reach {Y : Type} (f : (Y → Prop) → Y → Prop) : (Y → Prop) → Prop
| next {a} : Reach f a → Reach f (f a)
| join (c) : (∀ a, c a → Reach f a) →
    (∀ a, c a → ∀ b, c b → subP a b ∨ subP b a) → Reach f (merge c)

private theorem fixed {Y : Type} (f : (Y → Prop) → Y → Prop) (up : ∀ a, subP a (f a)) :
    ∃ a, Reach f a ∧ f a = a := by
  have trans {a b c : Y → Prop} (l : subP a b) (r : subP b c) : subP a c :=
    fun i hi => r i (l i hi)
  have cut (a) (good : ∀ b, Reach f b → subP b a → b ≠ a → subP (f b) a)
      (b) (hb : Reach f b) : subP b a ∨ subP (f a) b := by
    induction hb with
    | @next b rb ih =>
      rcases ih with ba|ba
      · by_cases eq : b = a
        · subst b; exact .inr (fun _ h => h)
        exact .inl (good b rb ba eq)
      · exact .inr (trans ba (up _))
    | join c _ _ ih =>
      by_cases all : ∀ x, c x → subP x a
      · exact .inl (by rintro i ⟨x,hx,hi⟩; exact all x hx i hi)
      obtain ⟨x,nx⟩ := Classical.not_forall.mp all
      have hx : c x := Classical.byContradiction (fun h => nx (fun t => False.elim (h t)))
      exact .inr (fun i hi => ⟨x,hx,(ih x hx).resolve_left (fun s => nx (fun _ => s)) i hi⟩)
  have nice (a) (ha : Reach f a) : ∀ b, Reach f b → subP b a → b ≠ a → subP (f b) a := by
    induction ha with
    | @next a _ ih =>
      intro b rb le diff
      have ba := (cut a ih b rb).resolve_right (fun rev => diff
        (funext fun i => propext ⟨le i,rev i⟩))
      by_cases eq : b = a
      · subst b; exact fun _ h => h
      exact trans (ih b rb ba eq) (up a)
    | join c _ _ ih =>
      intro b rb le diff
      by_cases good : ∀ a, c a → subP a b
      · apply False.elim ∘ diff
        exact funext fun i => propext ⟨le i,by rintro ⟨a,h,t⟩; exact good a h i t⟩
      obtain ⟨a,na⟩ := Classical.not_forall.mp good
      have ca : c a := Classical.byContradiction (fun h => na (fun t => False.elim (h t)))
      have ab : ¬ subP a b := fun s => na (fun _ => s)
      have ba := (cut a (ih a ca) b rb).resolve_right (fun rev => ab (trans (up _) rev))
      have fb := ih a ca b rb ba (by rintro rfl; exact ab (fun _ h => h))
      exact fun i hi => ⟨a,ca,fb i hi⟩
  let u := merge (Reach f)
  have ru : Reach f u := .join _ (fun _ r => r) (by
    intro a ra b rb
    rcases cut a (nice a ra) b rb with h | h
    · exact .inr h
    · exact .inl (trans (up _) h))
  exact ⟨u,ru,funext fun i => propext ⟨fun hi => ⟨_,.next ru,hi⟩,up _ i⟩⟩


omit [Laws K] in
theorem maximal (e : Noise E) : ∃ F, Noise F ∧ Extends E F ∧ TopRing F := by
  let OK (c : (K → Prop) → Prop) := Chain c ∧ ∀ X, c X → Noise X ∧ Extends E X
  have bound (c) (hc : OK c) : ∃ F, Noise F ∧ Extends E F ∧ ∀ X, c X → Extends X F := by
    by_cases empty : ¬ ∃ X, c X
    · exact ⟨E,e,.refl _,fun X hx => False.elim (empty ⟨X,hx⟩)⟩
    obtain ⟨X,hx⟩ := Classical.byContradiction empty
    have close (op : K → K → K) (cl : ∀ F, Noise F → ∀ x y, F x → F y → F (op x y))
        {x y} : unionE c x → unionE c y → unionE c (op x y) := by
      rintro ⟨A,ha,xa⟩ ⟨B,hb,yb⟩
      rcases hc.1 A ha B hb with ab|ba
      · exact ⟨B,hb,cl B (hc.2 B hb).1 _ _ (ab.1 _ xa) yb⟩
      · exact ⟨A,ha,cl A (hc.2 A ha).1 _ _ xa (ba.1 _ yb)⟩
    exact ⟨unionE c,⟨⟨X,hx,(hc.2 X hx).1.zero⟩,
        by rintro ⟨F,hf,t⟩; exact (hc.2 F hf).1.proper t,
        close _ (fun _ n _ _ => n.add),close _ (fun _ n _ _ => n.sub),
        close _ (fun _ n _ _ => n.mul)⟩,
        (hc.2 X hx).2.trans (subU hc.1 hx),fun _ h => subU hc.1 h⟩
  apply Classical.byContradiction
  intro bad
  have step (c) : ∃ d, subP c d ∧ (OK c → OK d ∧ d ≠ c) := by
    by_cases hc : OK c
    case neg => exact ⟨c,fun _ h => h,fun h => False.elim (hc h)⟩
    obtain ⟨F,f,ef,cf⟩ := bound c hc
    obtain ⟨G,ng⟩ := Classical.not_forall.mp
      (show ¬ TopRing F from fun top => bad ⟨F,f,ef,top⟩)
    have g : Noise G := Classical.byContradiction fun h => ng (fun n => False.elim (h n))
    have fg : Extends F G := Classical.byContradiction fun h => ng (fun _ u => False.elim (h u))
    refine ⟨fun X => c X ∨ X = G,fun _ h => .inl h,fun _ => ⟨⟨?_,?_⟩,?_⟩⟩
    · rintro A (ha|rfl) B (hb|rfl)
      · exact hc.1 A ha B hb
      · exact .inl ((cf _ ha).trans fg)
      · exact .inr ((cf _ hb).trans fg)
      · exact .inl (.refl _)
    · rintro A (ha|rfl)
      · exact hc.2 A ha
      · exact ⟨g,ef.trans fg⟩
    · intro eq
      have cg : c G := (congrFun eq G).mp (.inr rfl)
      exact ng (fun _ _ => funext fun i => propext ⟨(cf _ cg).1 i,fg.1 i⟩)
  let f := fun c => Classical.choose (step c)
  have spec := fun c => Classical.choose_spec (step c)
  obtain ⟨c,rc,eq⟩ := fixed f (fun c => (spec c).1)
  have ok : OK c := by
    clear eq
    induction rc with
    | next _ ih => exact ((spec _).2 ih).1
    | join t _ chain ih =>
      constructor
      · rintro A ⟨a,ha,hA⟩ B ⟨b,hb,hB⟩
        rcases chain a ha b hb with ab|ba
        · exact (ih b hb).1 _ (ab _ hA) _ hB
        · exact (ih a ha).1 _ hA _ (ba _ hB)
      · rintro A ⟨a,ha,hA⟩; exact (ih a ha).2 A hA
  exact ((spec c).2 ok).2 eq

theorem best (e : Noise E) (top : TopRing E) {Y : Type}
    (f : Y → K) (l : List Y) (hl : l ≠ []) :
    ∃ p ∈ l, ∀ j ∈ l, ∃ u, Safe E u ∧ f j = u * f p := by
  obtain ⟨F,a,ef,k⟩ := pivot e f l hl
  rwa [top F a ef] at k

end Layer
