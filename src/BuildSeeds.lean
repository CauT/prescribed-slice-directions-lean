import BuildAll
/-! Choose the generators once, handle every diagonal in their common span. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat} {c : X}
variable {b : Budget A} {o : X → A} {R : X → X → K}
variable {T U : Tensor A X K}

variable {S : List A} {x : A → X} {t : A → Nat} {f : A → X → Prop}

def Sound (z : Int → K) (m : Int) (b : Budget A) (h : Nat) (c : X) (o : X → A) :=
  ∃ R, ∀ u, Can z m b h c o R (atom u)

def Active (z : Int → K) (m : Int) (b : Budget A) (h : Nat) (c : X) (o : X → A)
    (R : X → X → K) (S : List A) (x : A → X) (t : A → Nat) (f : A → X → Prop) :=
  ∀ i ∈ S, Inside z m b h c o R i (stem z m h c (x i) (powZ z m (t i)) (f i))

theorem buildSeeds (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A)
    (nd : S.Nodup) (sn : S ≠ []) (out : ∃ i, i ∉ S)
    (cost : total t S ≤ b (· ∈ S)) (bounded : ∀ i ∈ S, t i ≤ h)
    (xc : ∀ i ∈ S, x i ≠ c) (place : ∀ i ∈ S, o (x i) = i)
    (disj : ∀ i ∈ S, ∀ j ∈ S, ∀ u, f i u → f j u → i = j)
    (y : X) (p : K) (g : X → Prop) (spare : ∀ i ∈ S, x i ≠ y)
    (pay : ∀ R, Active z m b h c o R S x t f →
      (y ≠ c → Inside z m b h c o R (o y) (stem z m h c y p g)) →
      (∀ i ∈ S, Can z m b h c o R (tip c (x i) i (powZ z m (t i)))) ∧
      (y ≠ c → Can z m b h c o R (tip c y (o y) p))) :
    Sound z m b h c o := by
  refine SliceSpan.seeds (f:=f) hz (payZero hz) (payMulti hz)
    (fun i => powZ z m (t i)) xc place y p g spare ?_
  exact fun R act extra => ⟨starAtom hz hm ha nd sn out cost bounded xc place act disj,
    pay R act extra⟩

theorem buildOne (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A)
    (u : X) (uc : u ≠ c) (cost : h ≤ b (· = o u)) : Sound z m b h c o := by
  let i := o u
  have si (k : A) : k ∈ [i] → k = i := by simp
  obtain ⟨j,ji,_⟩ := ha i i
  refine buildSeeds (x:=fun _ => u) (t:=fun _ => h) (f:=fun _ _ => False)
    hz hm ha (S:=[i]) (by simp) (by simp) ⟨j,by simp [ji]⟩
    ?_ (fun _ _ => Nat.le_refl _) (fun _ _ => uc)
    (fun k hk => (si k hk).symm) (fun _ _ _ _ _ bad => False.elim bad)
    c 0 (fun _ => False) (fun _ _ => uc) ?_
  · simpa only [i,total,Nat.add_zero,List.mem_singleton] using cost
  intro R _ _
  refine ⟨?_,fun e => False.elim (e rfl)⟩
  intro k _
  apply SliceSpan.pay
  intro w
  unfold tip
  split
  · exact payMulti hz ⟨0-1,by rw [Int.mul_sub,Int.mul_zero,Int.mul_one,hz.sub,hz.zero,powZ_nat hz hm]⟩
  · exact payZero hz

theorem separateOwner (place : ∀ i ∈ S, o (x i) = i) {i j : A}
    (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j) : x i ≠ x j :=
  fun e => ij ((place i hi).symm.trans ((congrArg o e).trans (place j hj)))

/-- A neighbour in the saturated case, or a spare pivot on an unused axis. -/
theorem buildRoute (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A)
    (nd : S.Nodup) (sn : S ≠ []) (out : ∃ i, i ∉ S)
    (cost : total t S ≤ b (· ∈ S)) (bounded : ∀ i ∈ S, t i ≤ h)
    (xc : ∀ i ∈ S, x i ≠ c) (place : ∀ i ∈ S, o (x i) = i)
    (y : X) (spare : ∀ i ∈ S, x i ≠ y) (send : A → A)
    (ok : ∀ i ∈ S, delta b h i ≤ t i ∧ i ≠ send i ∧
      ((send i ∈ S ∧ h ≤ t i + t (send i) + two b i (send i)) ∨
        (y ≠ c ∧ send i = o y))) :
    Sound z m b h c o := by
  let f := fun j u => ∃ i ∈ S, x i = u ∧ send i = j
  have disj : ∀ i ∈ S, ∀ j ∈ S, ∀ u, f i u → f j u → i = j := by
    rintro i _ j _ u ⟨r,hr,xr,ri⟩ ⟨s,hs,xs,sj⟩
    have eq := (place r hr).symm.trans ((congrArg o (xr.trans xs.symm)).trans (place s hs))
    exact ri.symm.trans ((congrArg send eq).trans sj)
  apply buildSeeds hz hm ha nd sn out cost bounded xc place disj y 0 (f (o y)) spare
  intro R act extra
  refine ⟨?_,fun _ => .pay fun w => by simp only [tip,subS,ite_self]; exact payZero hz⟩
  intro i hi
  obtain ⟨lo,ne,recv⟩ := ok i hi
  have hit : f (send i) (x i) := ⟨i,hi,rfl,rfl⟩
  rcases recv with ⟨hs,le⟩|⟨yc,eq⟩
  · exact plainTip hz hm ha ne lo (xc _ hs) (separateOwner place hi hs ne)
      (xc _ hi) hit (act _ hs) (.inr ⟨t (send i),rfl,le⟩)
  · rw [eq] at ne hit
    exact plainTip hz hm ha ne lo yc (spare _ hi) (xc _ hi) hit (extra yc) (.inl rfl)

/-- The spare label y is assigned to the same axis as an active pivot.
Only that axis and j need nonzero ordinary corrections. -/
theorem buildRich (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A)
    (nd : S.Nodup) (sn : S ≠ []) (out : ∃ i, i ∉ S)
    (cost : total (delta b h) S ≤ b (· ∈ S))
    (xc : ∀ i ∈ S, x i ≠ c) (place : ∀ i ∈ S, o (x i) = i)
    (y : X) (yc : y ≠ c) (spare : ∀ i ∈ S, x i ≠ y)
    (sy : o y ∈ S) (j : A) (sj : j ∈ S) (ne : o y ≠ j) :
    Sound z m b h c o := by
  let i := o y
  let f := fun k u => (k = i ∧ ∃ l ∈ S, l ≠ i ∧ x l = u) ∨
    (k = j ∧ (u = x i ∨ u = y))
  have sep (u) (p : ∃ l ∈ S, l ≠ i ∧ x l = u) (q : u = x i ∨ u = y) : False := by
    obtain ⟨l,hl,li,rfl⟩ := p
    exact q.elim (separateOwner place hl sy li) (spare l hl)
  have disj : ∀ r ∈ S, ∀ s ∈ S, ∀ u, f r u → f s u → r = s := by
    rintro r _ s _ u (⟨e,p⟩|⟨e,p⟩) (⟨d,q⟩|⟨d,q⟩)
    · exact e.trans d.symm
    · exact False.elim (sep u p q)
    · exact False.elim (sep u q p)
    · exact e.trans d.symm
  let t := delta b h
  have bound (l) (_ : l ∈ S) : t l ≤ h := Nat.sub_le _ _
  apply buildSeeds hz hm ha nd sn out cost bound xc place disj y (powZ z m (t i))
    (fun _ => False) spare
  intro R act extra
  have hi : f j (x i) := .inr ⟨rfl,.inl rfl⟩
  have hy : f j y := .inr ⟨rfl,.inr rfl⟩
  have miss : ¬ f i y := by
    rintro (⟨_,l,hl,_,eq⟩|⟨eq,_⟩)
    · exact spare l hl eq
    · exact ne eq
  refine ⟨?_,?_⟩
  · intro l hl
    by_cases li : l = i
    · subst l
      exact crossTip hz hm ha ne (Nat.le_refl _) (Nat.le_refl _)
        (xc _ sj) (separateOwner place sy sj ne) (xc _ sy) yc (spare _ sy)
        hi (fun bad => bad) (act _ sj) (extra yc)
    have hit : f i (x l) := .inl ⟨rfl,l,hl,li,rfl⟩
    exact forkTip hz hm ha li (Nat.le_refl _) (xc _ sy) (separateOwner place hl sy li)
      (xc _ hl) yc (spare _ hl) hit (fun bad => bad) (act _ sy) (extra yc)
  · intro _
    exact crossTip hz hm ha ne (Nat.le_refl _) (Nat.le_refl _)
      (xc _ sj) (spare _ sj).symm yc (xc _ sy) (spare _ sy).symm
      hy miss (act _ sj) (act _ sy)

end Layer
