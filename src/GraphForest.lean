import LayerSpec

/-! A no-isolate graph can be thinned to a disjoint union of stars.
Each component carries a distinguished heaviest edge. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A : Type} {b : Budget A} {h : Nat} {S T : List A}

theorem graphRemove [BEq A] [LawfulBEq A] (t : A → Nat) (nd : S.Nodup) {x : A} (hx : x ∈ S) :
    total t S = t x + total t (S.erase x) := by
  induction S with
  | nil => simp at hx
  | cons y S ih =>
    obtain ⟨hy, nd⟩ := List.nodup_cons.mp nd
    by_cases ex : y = x
    · subst y
      simp [total]
    · rw [List.erase_cons_tail (by simp [ex]),total,total,ih nd ((List.mem_cons.mp hx).resolve_left (Ne.symm ex))]
      omega

theorem graphPermTotal (t : A → Nat) (ns : S.Nodup) (nt : T.Nodup)
    (same : ∀ x, x ∈ S ↔ x ∈ T) : total t S = total t T := by
  suffices perm : ∀ {l r : List A}, l.Perm r → total t l = total t r from
    perm (Tabulate.permExt _ _ ns nt same)
  intro l r p
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [total,total,ih]
  | swap _ _ _ => exact Nat.add_left_comm _ _ _
  | trans _ _ ih jh => exact ih.trans jh

theorem graphAppendTotal (t : A → Nat) (S T : List A) :
    total t (S++T) = total t S + total t T := by
  induction S with
  | nil => simp [total]
  | cons x S ih => rw [List.cons_append,total,total,ih,Nat.add_assoc]

theorem graphEqTotal (p q : A → Nat) (e : ∀ i ∈ S, p i = q i) :
    total p S = total q S := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    rw [total,total,e _ (List.mem_cons_self ..),ih (fun i hi => e i (List.mem_cons_of_mem _ hi))]

theorem two_symm (b : Budget A) (i j : A) : two b i j = two b j i :=
  congrArg b (funext fun _ => propext and_comm)

def linkCost (b : Budget A) (h : Nat) (i j : A) :=
  h - two b i j - delta b h i - delta b h j

/-- A partition of the vertices into stars. In each block x :: y :: leaves,
x is the centre and xy is an edge of maximum weight. The index is the
sum of the block weights, independently of the order of the input list. -/
inductive Forest (b : Budget A) (h : Nat) (E : A → A → Prop) : List A → Nat → Prop
  | nil : Forest b h E [] 0
  | step {S : List A} {x y : A} {L R : List A} {w : Nat} :
      S.Nodup → (x :: y :: (L++R)).Nodup →
      (∀ i, i ∈ S ↔ i ∈ x :: y :: (L++R)) →
      E x y → (∀ i ∈ L, E x i ∧ linkCost b h x i ≤ linkCost b h x y) →
      Forest b h E R w → Forest b h E S (linkCost b h x y + w)

private theorem heaviest (t : A → Nat) (non : S ≠ []) :
    ∃ i ∈ S, ∀ j ∈ S, t j ≤ t i := by
  induction S with
  | nil => contradiction
  | cons x S ih =>
    by_cases emp : S = []
    · exact ⟨x,by simp,by simp [emp]⟩
    obtain ⟨i,hi,high⟩ := ih emp
    by_cases le : t i ≤ t x
    · refine ⟨x, by simp, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|mem
      · exact Nat.le_refl _
      · exact Nat.le_trans (high j mem) le
    · refine ⟨i, List.mem_cons_of_mem _ hi, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|mem
      · omega
      · exact high j mem

variable {E : A → A → Prop}

private theorem startStar (ne : S ≠ []) (sym : ∀ x y, E x y → E y x)
    (adj : ∀ x ∈ S, ∃ y ∈ S, x ≠ y ∧ E x y) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ E x y ∧
    ∀ z ∈ S, z ≠ x → z ≠ y → ∃ u ∈ S, z ≠ u ∧ E z u ∧ u ≠ y := by
  by_cases leaf : ∃ y ∈ S, ∃ x ∈ S, y ≠ x ∧ E y x ∧
      ∀ z ∈ S, y ≠ z → E y z → z = x
  · obtain ⟨y,hy,x,hx,diff,edge,uniq⟩ := leaf
    refine ⟨x,hx,y,hy,diff.symm,sym _ _ edge,?_⟩
    intro z hz zx zy
    obtain ⟨u,hu,zu,link⟩ := adj z hz
    exact ⟨u,hu,zu,link,by rintro rfl; exact zx (uniq z hz zy.symm (sym _ _ link))⟩
  · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨y,hy,diff,edge⟩ := adj x hx
    refine ⟨x,hx,y,hy,diff,edge,?_⟩
    intro z hz _ zy
    apply Classical.byContradiction
    intro fail
    have uniq (u) (hu : u ∈ S) (zu : z ≠ u) (link : E z u) : u = y :=
      Classical.byContradiction fun d => fail ⟨u,hu,zu,link,d⟩
    obtain ⟨u,hu,zu,link⟩ := adj z hz
    exact leaf ⟨z,hz,y,hy,zy,(uniq _ hu zu link) ▸ link,uniq⟩

private theorem peelStar (nd : S.Nodup) (ne : S ≠ [])
    (sym : ∀ x y, E x y → E y x) (adj : ∀ x ∈ S, ∃ y ∈ S, x ≠ y ∧ E x y) :
    ∃ (x : A) (L R : List A), (x :: (L++R)).Nodup ∧
      (∀ i, i ∈ S ↔ i ∈ x :: (L++R)) ∧ L ≠ [] ∧ (∀ i ∈ L, E x i) ∧
      (∀ i ∈ R, ∃ j ∈ R, i ≠ j ∧ E i j) := by
  obtain ⟨x,hx,y,hy,xy,link,escape⟩ := startStar ne sym adj
  let P (z : A) := z ≠ x ∧ z ≠ y ∧
      ∃ u ∈ S, z ≠ u ∧ E z u ∧ u ≠ x ∧ u ≠ y
  let L := S.filter (fun i => decide (i ≠ x ∧ ¬ P i))
  let R := S.filter (fun i => decide (P i))
  have ml (i : A) : i ∈ L ↔ i ∈ S ∧ i ≠ x ∧ ¬ P i := by simp [L]
  have mr (i : A) : i ∈ R ↔ i ∈ S ∧ P i := by simp [R]
  have yl : y ∈ L := (ml y).mpr ⟨hy,xy.symm,fun he => he.2.1 rfl⟩
  refine ⟨x,L,R, List.nodup_cons.mpr ⟨?_,List.pairwise_append.mpr
    ⟨List.Pairwise.filter _ nd,List.Pairwise.filter _ nd,?_⟩⟩,?_,
    fun e => List.not_mem_nil y (e ▸ yl),?_,?_⟩
  · intro mem
    rcases List.mem_append.mp mem with h|h
    · exact ((ml x).mp h).2.1 rfl
    · exact ((mr x).mp h).2.1 rfl
  · rintro i hi j hj rfl
    exact ((ml i).mp hi).2.2 ((mr i).mp hj).2
  · intro i
    rw [List.mem_cons,List.mem_append,ml,mr]
    by_cases ix : i = x
    · subst i; simp [hx]
    constructor
    · intro hi
      by_cases pi : P i
      · exact .inr (.inr ⟨hi,pi⟩)
      · exact .inr (.inl ⟨hi,ix,pi⟩)
    · rintro (eq|⟨mem,_⟩|⟨mem,_⟩)
      · exact False.elim (ix eq)
      · exact mem
      · exact mem
  · intro i hi
    obtain ⟨mem,ix,np⟩ := (ml i).mp hi
    by_cases iy : i = y
    · rw [iy]; exact link
    obtain ⟨u,hu,iu,edge,uy⟩ := escape i mem ix iy
    have ux : u = x := Classical.byContradiction fun diff =>
      np ⟨ix,iy,u,hu,iu,edge,diff,uy⟩
    rw [← ux]
    exact sym _ _ edge
  · intro i hi
    obtain ⟨mem,ix,iy,j,hj,ij,edge,jx,jy⟩ := (mr i).mp hi
    exact ⟨j,(mr _).mpr ⟨hj,jx,jy,i,mem,ij.symm,sym _ _ edge,ix,iy⟩,ij,edge⟩


theorem thinForest (b : Budget A) (h : Nat) (nd : S.Nodup)
    (sym : ∀ x y, E x y → E y x) (adj : ∀ x ∈ S, ∃ y ∈ S, x ≠ y ∧ E x y) :
    ∃ w, Forest b h E S w := by
  suffices ∀ n, ∀ T : List A, T.length = n → T.Nodup →
      (∀ x ∈ T, ∃ y ∈ T, x ≠ y ∧ E x y) → ∃ w, Forest b h E T w from this _ S rfl nd adj
  intro n
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    intro T len nt cov
    by_cases emp : T = []
    · subst T; exact ⟨0,.nil⟩
    obtain ⟨x,L,R,nall,mem,non,star,next⟩ := peelStar nt emp sym cov
    have cmp := Strip.count nall (fun i hi => (mem i).mpr hi)
    rw [List.length_cons,List.length_append] at cmp
    obtain ⟨nx,both⟩ := List.nodup_cons.mp nall
    obtain ⟨nl,nr,dis⟩ := List.pairwise_append.mp both
    obtain ⟨w,sub⟩ := ih _ (show R.length < n by omega) R rfl nr next
    obtain ⟨y,hy,heavy⟩ := heaviest (linkCost b h x) non
    have out : ∀ i, i ∈ L.erase y ↔ i ≠ y ∧ i ∈ L := fun _ => List.Nodup.mem_erase_iff nl
    have same (i : A) : i ∈ T ↔ i ∈ x :: y :: (L.erase y ++ R) := by
      rw [mem,List.mem_cons,List.mem_append,List.mem_cons,List.mem_cons,List.mem_append,out]
      by_cases iy : i = y
      · subst i; simp [hy]
      · simp [iy]
    refine ⟨_,.step nt (List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr
      ⟨?_,List.pairwise_append.mpr ⟨List.Nodup.erase _ nl,nr,?_⟩⟩⟩) same (star y hy)
      (fun i hi => ⟨star i ((out i).mp hi).2,heavy i ((out i).mp hi).2⟩) sub⟩
    · intro hmem
      rcases List.mem_cons.mp hmem with eq|m
      · exact nx (List.mem_append_left _ (eq.symm ▸ hy))
      · rcases List.mem_append.mp m with ml|mr
        · exact nx (List.mem_append_left _ ((out x).mp ml).2)
        · exact nx (List.mem_append_right _ mr)
    · intro m
      rcases List.mem_append.mp m with ml|mr
      · exact ((out y).mp ml).1 rfl
      · exact dis y hy y mr rfl
    · exact fun i hi => dis i ((out i).mp hi).2

theorem Forest.bound {w : Nat} (F : Forest b h E S w) {t : A → Nat}
    (low : ∀ i ∈ S, delta b h i ≤ t i)
    (edge : ∀ i j, E i j → h ≤ t i + t j + two b i j) :
    total (delta b h) S + w ≤ total t S := by
  induction F with
  | nil => exact Nat.le_refl _
  | @step S x y L R w ns nr same link _ _ ih =>
    have lows := fun i hi => low i ((same i).mpr hi)
    have dx := lows x (by simp)
    have dy := lows y (by simp)
    have xy := edge _ _ link
    have ll : total (delta b h) L ≤ total t L :=
      graphMonoTotal (fun i hi => lows i (by simp [hi]))
    have rr := ih (fun i hi => lows i (by simp [hi]))
    rw [graphPermTotal _ ns nr same,graphPermTotal t ns nr same]
    simp only [total,graphAppendTotal,linkCost]
    omega


theorem Forest.assign {w : Nat} (F : Forest b h E S w) :
    ∃ t : A → Nat, total t S = total (delta b h) S + w ∧
      ∀ i ∈ S, delta b h i ≤ t i ∧ ∃ j ∈ S, i ≠ j ∧ h ≤ t i + t j + two b i j := by
  induction F with
  | nil => exact ⟨fun _ => 0,rfl,by simp⟩
  | @step S x y L R w ns nr same _ links _ ih =>
    obtain ⟨u,cap,prop⟩ := ih
    obtain ⟨nx,ny⟩ := List.nodup_cons.mp nr
    obtain ⟨ym,lr⟩ := List.nodup_cons.mp ny
    have ⟨_,_,dis⟩ := List.pairwise_append.mp lr
    let t := fun i => if i = x then delta b h x + linkCost b h x y
      else if i ∈ R then u i else delta b h i
    have tx : t x = delta b h x + linkCost b h x y := if_pos rfl
    have leaf (i : A) (hi : i ∈ y :: L) :
        i ≠ x ∧ t i = delta b h i ∧ h ≤ t x + t i + two b x i := by
      have ie : i ∈ y :: (L++R) := by
        simpa only [List.cons_append] using List.mem_append_left R hi
      have d : i ≠ x := fun e => nx (e ▸ ie)
      have m : i ∉ R := by
        intro im
        rcases List.mem_cons.mp hi with rfl|il
        · exact ym (List.mem_append_right _ im)
        · exact dis i il i im rfl
      have v : linkCost b h x i ≤ linkCost b h x y := by
        rcases List.mem_cons.mp hi with rfl|il
        · exact Nat.le_refl _
        · exact (links i il).2
      have ti : t i = delta b h i := by simp only [t,if_neg d,if_neg m]
      refine ⟨d,ti,?_⟩
      unfold linkCost at *
      omega
    have tr (i : A) (hi : i ∈ R) : t i = u i := by
      have diff : i ≠ x := fun e => nx (List.mem_cons_of_mem _ (List.mem_append_right _ (e ▸ hi)))
      simp only [t,if_neg diff,if_pos hi]
    have sx := (same x).mpr (by simp)
    refine ⟨t,?_,?_⟩
    · rw [graphPermTotal t ns nr same,graphPermTotal (delta b h) ns nr same]
      have tl : total t L = total (delta b h) L :=
        graphEqTotal _ _ (fun i hi => (leaf i (List.mem_cons_of_mem _ hi)).2.1)
      simp only [total,graphAppendTotal,tx,(leaf y (by simp)).2.1,tl,graphEqTotal t u tr,cap]
      omega
    · intro i hi
      have ok := (same i).mp hi
      rw [List.mem_cons, ← List.cons_append, List.mem_append] at ok
      rcases ok with ix|il|ir
      · subst i
        have p := leaf y (by simp)
        exact ⟨by rw [tx]; omega,y,(same y).mpr (by simp),p.1.symm,p.2.2⟩
      · obtain ⟨ix,ti,p⟩ := leaf i il
        exact ⟨Nat.le_of_eq ti.symm,x,sx,ix,by rw [two_symm,Nat.add_comm (t i)]; exact p⟩
      · obtain ⟨lo,j,jr,d,e⟩ := prop i ir
        rw [tr i ir]
        exact ⟨lo,j,(same j).mpr (by simp [jr]),d,by rw [tr j jr]; exact e⟩

/-- Forest minimization and integer neighbour constraints give the same budget test. -/
theorem forest_iff (nd : S.Nodup) {C : Nat} :
    (∃ w, Forest b h (fun _ _ => True) S w ∧ total (delta b h) S + w ≤ C) ↔
    ∃ t : A → Nat, total t S ≤ C ∧
      ∀ i ∈ S, delta b h i ≤ t i ∧ ∃ j ∈ S, i ≠ j ∧ h ≤ t i + t j + two b i j := by
  constructor
  · rintro ⟨w,F,le⟩
    obtain ⟨t,cap,adj⟩ := F.assign
    exact ⟨t,by omega,adj⟩
  · rintro ⟨t,cap,adj⟩
    let P := fun i j => h ≤ t i + t j + two b i j
    have sym (i j) (ij : P i j) : P j i := by
      dsimp only [P]
      rw [Nat.add_comm (t j),two_symm]
      exact ij
    obtain ⟨w,F⟩ := thinForest b h nd sym (fun i hi => (adj i hi).2)
    have bound := F.bound (t:=t) (fun i hi => (adj i hi).1) (fun _ _ e => e)
    have erase : ∀ {T : List A} {v : Nat}, Forest b h P T v →
        Forest b h (fun _ _ => True) T v := by
      intro T v Hv
      induction Hv with
      | nil => exact .nil
      | step a b m _ l _ ih => exact .step a b m trivial (fun i hi => ⟨trivial,(l i hi).2⟩) ih
    exact ⟨w,erase F, Nat.le_trans bound cap⟩

end Layer
