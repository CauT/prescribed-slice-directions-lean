import BuildCell
/-! The last diagonal is removed by a telescope over just the chosen set
of axes. Disjoint ordinary supports secure the lone-star prohibition. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat} {c : X}
variable {b : Budget A} {o : X → A} {R : X → X → K}
variable {T U : Tensor A X K}

variable {S : List A} {Q V : A → X → K} {x : A → X} {t : A → Nat} {f : A → X → Prop}

/-- The product identity needs only zero, addition and the selected rows. -/
theorem telescopeWith (P : Tensor A X K → Prop) (zero : P (fun _ => 0))
    (add : ∀ {f g}, P f → P g → P (fun w => f w + g w)) (nd : S.Nodup)
    (inside : ∀ i ∈ S, ∀ g : Tensor A X K, Away i g →
      P (fun w => (Q i (w i) - V i (w i)) * g w))
    (g : Tensor A X K) (away : ∀ i ∈ S, Away i g) :
    P (fun w =>
      (prod (fun i => Q i (w i)) S - prod (fun i => V i (w i)) S) * g w) := by
  induction S generalizing g with
  | nil =>
    simp only [prod,subS,mulC (0:K),mulZ]
    exact zero
  | cons a l ih =>
    obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
    have rest (k) (hk : k ∈ l) : k ∈ a::l := List.mem_cons_of_mem _ hk
    have head := inside a (by simp)
      (fun w => prod (fun i => Q i (w i)) l * g w) (by
        intro w u e
        dsimp only
        rw [away a (by simp) w u e]
        exact congrArg (fun y => y * g u)
          (prod_congr _ _ _ fun i hi => congrArg _ (e _ (fun eq => na (eq ▸ hi)))))
    have tail := ih nl (fun i hi => inside i (rest _ hi))
      (fun w => V a (w a) * g w) (by
        intro i hi w u e
        dsimp only
        rw [away _ (rest i hi) w u e,e a (fun eq => na (eq.symm ▸ hi))])
    have step (q v r s p : K) :
        (q*r-v*s)*p = (q-v)*(r*p)+(r-s)*(v*p) := by
      have tri (x y z : K) : x-y+(y-z)=x-z := by
        rw [← cross,addC x y]
        simpa only [subS,addZ,addC (0:K)] using cross y x y z
      rw [mulC _ p,distS,mulC _ (r*p),distS,mulC _ (v*p),distS,
        mulC (r*p) q,mulC (r*p) v,mulC (v*p) r,mulC (v*p) s]
      simp only [← mulA]
      rw [mulC r v,mulC s v,tri,mulA p,mulA p, mulC p (q*r),mulC p (v*s)]
    simp only [prod,step]
    exact add head tail

noncomputable def pack (c : X) (S : List A) (Q : A → X → K) (w : A → X) : K :=
  if ∀ i, i ∉ S → w i = c then prod (fun i => Q i (w i)) S else 0

theorem telescopePackWith (P : Tensor A X K → Prop) (zero : P (fun _ => 0))
    (add : ∀ {f g}, P f → P g → P (fun w => f w + g w)) (nd : S.Nodup)
    (inside : ∀ i ∈ S, ∀ g : Tensor A X K, Away i g →
      P (fun w => (Q i (w i) - V i (w i)) * g w)) :
    P (fun w => pack c S Q w - pack c S V w) := by
  let g := fun w : A → X => if ∀ i, i ∉ S → w i = c then (1:K) else 0
  have away (i) (hi : i ∈ S) : Away i g := by
    intro w y eq
    have iff : (∀ j, j ∉ S → w j = c) ↔ (∀ j, j ∉ S → y j = c) := by
      have ag (j) (hj : j ∉ S) := eq j (fun e => hj (e.symm ▸ hi))
      exact ⟨fun a j hj => (ag _ hj).symm.trans (a j hj),
       fun a j hj => (ag _ hj).trans (a j hj)⟩
    simp only [g,iff]
  have e (w) : pack c S Q w - pack c S V w =
      (prod (fun i => Q i (w i)) S - prod (fun i => V i (w i)) S) * g w := by
    simp only [pack,g]
    split
    · rw [mulO]
    · rw [mulZ,subS]
  simp only [e]
  exact telescopeWith P zero add nd inside g away

theorem telescope (hz : IntegerMap z) (nd : S.Nodup)
    (inside : ∀ i ∈ S, Inside z m b h c o R i (fun u => Q i u - V i u))
    (g : Tensor A X K) (away : ∀ i ∈ S, Away i g) :
    Can z m b h c o R (fun w =>
      (prod (fun i => Q i (w i)) S - prod (fun i => V i (w i)) S) * g w) :=
  telescopeWith (Can z m b h c o R) (.pay fun _ => payZero hz) SliceSpan.add nd inside g away

theorem telescopePack (hz : IntegerMap z) (nd : S.Nodup)
    (inside : ∀ i ∈ S, Inside z m b h c o R i (fun u => Q i u - V i u)) :
    Can z m b h c o R (fun w => pack c S Q w - pack c S V w) :=
  telescopePackWith (Can z m b h c o R) (.pay fun _ => payZero hz) SliceSpan.add nd inside

theorem Can.peel {F G : Tensor A X K} (fe : Can z m b h c o R F)
    (he : Can z m b h c o R (fun w => F w - G w)) : Can z m b h c o R G := by
  simpa only [Layer.peel] using fe.sub he

noncomputable def raw (z : Int → K) (m : Int) (t : A → Nat) (x : A → X)
    (i : A) (u : X) := if u = x i then powZ z m (-(t i:Int)) else 0

noncomputable def image (z : Int → K) (m : Int) (h : Nat) (t : A → Nat)
    (x : A → X) (c : X) (f : A → X → Prop) (i : A) (u : X) : K :=
  if u = x i then 0 else if u = c then 1 else if f i u then powZ z m ((h:Int)-t i) else 0

theorem unpack (hz : IntegerMap z) (hm : 2 ≤ m) (i : A)
    (si : Inside z m b h c o R i (stem z m h c (x i) (powZ z m (t i)) (f i))) :
    Inside z m b h c o R i
      (fun u => raw z m t x i u - image z m h t x c f i u) := by
  have eq : (fun u => raw z m t x i u - image z m h t x c f i u) =
       fun u => powZ z m (-(t i:Int))*stem z m h c (x i) (powZ z m (t i)) (f i) u := by
    funext u
    unfold raw image stem
    split
    · rw [subZ,mulO]
    split
    · rw [distS,mulZ,powZ_mul hz hm,show -(t i:Int)+t i=0 by omega,powZ_zero hz hm]
    split
    · rw [distS,mulZ,← powZ_nat hz hm,powZ_mul hz hm,show -(t i:Int)+h=h-t i by omega]
    · rw [subS,mulZ]
  rw [eq]
  exact si.scale _

theorem buildOpen (ha : Axes3 A) {w : A → X}
    (out : ∃ i, w i = c) (occ : ∃ i, w i ≠ c)
    (uniq : ∀ i j, w i ≠ c → w j ≠ c → w i = w j → i = j) :
    OpenCell c w := by
  obtain ⟨i,wi⟩ := out
  obtain ⟨j,wj⟩ := occ
  refine ⟨⟨j,i,fun e => wj (e.trans wi)⟩,⟨i,wi⟩,?_⟩
  intro r _ y yc same
  obtain ⟨v,vr,_⟩ := ha r r
  obtain ⟨u,ur,uv⟩ := ha r v
  have alone (k) (kr : k ≠ r) : w k ≠ c := fun e => yc ((same k kr).symm.trans e)
  exact uv (uniq u v (alone u ur) (alone v vr) ((same u ur).trans (same v vr).symm))

theorem canRaw (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A)
    (nd : S.Nodup) (sn : S ≠ []) (out : ∃ i, i ∉ S)
    (cost : total t S ≤ b (· ∈ S)) (xc : ∀ i ∈ S, x i ≠ c)
    (place : ∀ i ∈ S, o (x i) = i) :
    Can z m b h c o R (pack c S (raw z m t x)) := by
  apply SliceSpan.pay
  intro w
  rw [pack]
  split
  case isFalse => exact payZero hz
  case isTrue outside =>
    by_cases nz : prod (fun i => raw z m t x i (w i)) S = 0
    · rw [nz]; exact payZero hz
    have value (i) (hi : i ∈ S) : w i = x i := by
      apply Classical.byContradiction
      intro bad
      exact liveFactor nd _ nz i hi (if_neg bad)
    have active (i) : w i ≠ c ↔ i ∈ S :=
      ⟨fun h => Classical.byContradiction (fun hi => h (outside i hi)),
       fun hi e => xc _ hi ((value i hi).symm.trans e)⟩
    obtain ⟨r,hr⟩ := out
    have ok : OpenCell c w := by
      obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil S sn
      apply buildOpen ha ⟨r,outside r hr⟩ ⟨j,(active _).mpr hj⟩
      intro i k wi wk eq
      have si := (active i).mp wi
      have sk := (active k).mp wk
      rw [value i si,value k sk] at eq
      exact (place i si).symm.trans ((congrArg o eq).trans (place k sk))
    refine ⟨?_,fun h => False.elim (h ok)⟩
    have product (l : List A) :
        prod (fun i => powZ z m (-(t i:Int))) l = powZ z m (-((total t l:Nat):Int)) := by
      induction l with
      | nil => simp only [prod,total,Int.natCast_zero,Int.neg_zero,powZ_zero hz hm]
      | cons a l ih =>
        rw [prod,ih,powZ_mul hz hm,total,show -(t a:Int)+ -((total t l:Nat):Int) =
          -((t a + total t l:Nat):Int) by omega]
    have eq : prod (fun i => raw z m t x i (w i)) S = powZ z m (-((total t S:Nat):Int)) :=
      (prod_congr S _ _ (fun i hi => if_pos (value i hi))).trans (product S)
    rw [eq, show (fun i => w i ≠ c) = (· ∈ S) from funext fun i => propext (active i)]
    exact powZ_den hz hm (by omega)

theorem canImage (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A)
    (nd : S.Nodup) (out : ∃ i, i ∉ S)
    (bounded : ∀ i ∈ S, t i ≤ h) (xc : ∀ i ∈ S, x i ≠ c)
    (disj : ∀ i ∈ S, ∀ j ∈ S, ∀ u, f i u → f j u → i = j) :
    Can z m b h c o R (fun w => pack c S (image z m h t x c f) w - atom c w) := by
  apply SliceSpan.pay
  intro w
  by_cases all : ∀ i, w i = c
  · have one (i) (hi : i ∈ S) : image z m h t x c f i (w i) = 1 := by
      simp only [image,all i,if_neg (xc _ hi).symm,if_true]
    rw [pack,if_pos (fun i _ => all i),prodUnit S _ one,atom,if_pos all,subS]
    exact payZero hz
  rw [atom,if_neg all,subZ,pack]
  by_cases outside : ∀ i, i ∉ S → w i = c
  case neg => rw [if_neg outside]; exact payZero hz
  case pos =>
    rw [if_pos outside]
    let g := fun i => image z m h t x c f i (w i)
    by_cases nz : prod g S = 0
    · rw [nz]; exact payZero hz
    have needed (i) (hi : w i ≠ c) : i ∈ S ∧ f i (w i) := by
      have si : i ∈ S := Classical.byContradiction (fun miss => hi (outside _ miss))
      refine ⟨si,?_⟩
      apply Classical.byContradiction
      intro no
      exact liveFactor nd _ nz i si (by simp only [g,image,if_neg hi,if_neg no,ite_self])
    obtain ⟨r,hr⟩ := out
    have ok : OpenCell c w := by
      apply buildOpen ha ⟨r,outside _ hr⟩ (Classical.not_forall.mp all)
      intro i j wi wj eq
      exact disj i (needed i wi).1 j (needed j wj).1 _ (needed i wi).2
        (eq.symm ▸ (needed j wj).2)
    have prodInt (l : List A) (sub : ∀ i ∈ l, i ∈ S) : ∃ k, prod g l = z k := by
      induction l with
      | nil => exact ⟨1,hz.one.symm⟩
      | cons a l ih =>
        obtain ⟨q,eq⟩ := ih (fun i hi => sub i (List.mem_cons_of_mem _ hi))
        have int : ∃ v, g a = z v := by
          have le := bounded a (sub a (by simp))
          simp only [g,image]
          split
          · exact ⟨0,hz.zero.symm⟩
          split
          · exact ⟨1,hz.one.symm⟩
          split
          · obtain ⟨v,vv⟩ := powZ_mult hz hm
              (show ((0:Nat):Int) ≤ (h:Int)-t a by omega)
            exact ⟨_,vv⟩
          exact ⟨0,hz.zero.symm⟩
        obtain ⟨v,val⟩ := int
        exact ⟨v*q,by rw [prod,val,eq,hz.mul]⟩
    obtain ⟨k,hk⟩ := prodInt S (fun _ hi => hi)
    refine ⟨?_,fun h => False.elim (h ok)⟩
    rw [hk]
    exact ⟨_,(hz.mul ..).symm⟩

/-- Scaling the active factors gives the reciprocal of the product of
all pivot powers. The support of the resulting residual is controlled by
disjointness of the ordinary outputs. -/
theorem starAtom (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A)
    (nd : S.Nodup) (sn : S ≠ []) (out : ∃ i, i ∉ S)
    (cost : total t S ≤ b (· ∈ S)) (bounded : ∀ i ∈ S, t i ≤ h)
    (xc : ∀ i ∈ S, x i ≠ c) (place : ∀ i ∈ S, o (x i) = i)
    (si : ∀ i ∈ S, Inside z m b h c o R i (stem z m h c (x i) (powZ z m (t i)) (f i)))
    (disj : ∀ i ∈ S, ∀ j ∈ S, ∀ u, f i u → f j u → i = j) :
    Can z m b h c o R (atom c) := by
  have left : Can z m b h c o R (pack c S (raw z m t x)) :=
    canRaw hz hm ha nd sn out cost xc place
  have step := telescopePack hz nd (Q:=raw z m t x) (V:=image z m h t x c f)
    (fun i hi => unpack hz hm _ (si _ hi))
  have right := left.peel (G:=pack c S (image z m h t x c f)) step
  exact right.peel (G:=atom c) (canImage hz hm ha nd out bounded xc disj)

end Layer
