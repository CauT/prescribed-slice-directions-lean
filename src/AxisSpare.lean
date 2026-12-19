import AxisFork
import AxisCornerPair
/-! Ordinary diagonals in the spare-label construction.
The two opposite rows cancel their double-star entries exactly. -/
namespace Layer.Pure
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat} {c : X}
variable {a : A → Nat} {o : X → A} {R : X → X → K}
variable {T U : Tensor A X K}

variable {S : List A} {x : A → X} {t : A → Int} {f : A → X → Prop}

variable {u : X} {i j : A} {p : K}

private theorem receiverTip (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A)
    (ij : i ≠ j) {x y : X} (yc : y ≠ c) (xy : x ≠ y) (xc : x ≠ c)
    {g : X → Prop} (hit : g x) (si : Inside z m a h c o R j (stem z m h c y 0 g)) :
    Can z m a h c o R (tip c x i (powZ z m ((h:Int)-a i))) := by
  obtain ⟨L,li,lg,lx,lc⟩ := scaledHit (i:=i) hz hm _ (Int.le_refl _) yc xy xc si
  rw [if_pos hit] at lx
  apply pairedTip hz ha ij xc li (Inside.zero hz i) lx
    ⟨0,by rw [Int.mul_zero,hz.zero]⟩ lg (fun _ _ => grid0 hz)
  exact ⟨0,by rw [lc,mulZ,subS,subS,Int.mul_zero,hz.zero]⟩

/-- In the same-axis spare construction use the difference of the two
rows at the repeated axis. The star part drops out. -/
theorem forkTip (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A)
    (ij : i ≠ j) {t : Int} (ok : (h:Int) - a i ≤ t)
    {x y y' : X} (yc : y ≠ c) (xy : x ≠ y) (xc : x ≠ c)
    (yc' : y' ≠ c) (xy' : x ≠ y')
    {f f' : X → Prop} (hit : f x) (miss : ¬ f' x)
    (si : Inside z m a h c o R j (stem z m h c y p f))
    (si' : Inside z m a h c o R j (stem z m h c y' p f')) :
    Can z m a h c o R (tip c x i (powZ z m t)) := by
  obtain ⟨L,li,lg,lx,lc⟩ := scaledHit hz hm t ok yc xy xc si
  obtain ⟨J,ji,jg,jx,jc⟩ := scaledHit hz hm t ok yc' xy' xc si'
  rw [if_pos hit] at lx
  rw [if_neg miss] at jx
  apply pairedTip hz ha ij xc (li.sub ji) (Inside.zero hz i) _ ⟨0,by rw [Int.mul_zero,hz.zero]⟩
    (fun u hu => Grid.sub hz (lg u hu) (jg u hu)) (fun _ _ => grid0 hz)
  · rw [lc,jc,subS,subS]; exact ⟨0,by rw [Int.mul_zero,hz.zero]⟩
  · rw [lx,jx,subZ]

/-- In the opposite direction the two double-star entries have exactly
equal coefficients, so no condition on that denominator is needed. -/
theorem crossTip (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A)
    (ij : i ≠ j) {t s : Int} (ok : (h:Int) - a i ≤ t) (ok' : (h:Int) - a j ≤ s)
    {x y y' : X} (yc : y ≠ c) (xy : x ≠ y) (xc : x ≠ c)
    (yc' : y' ≠ c) (xy' : x ≠ y')
    {f f' : X → Prop} (hit : f x) (miss : ¬ f' x)
    (si : Inside z m a h c o R j (stem z m h c y (powZ z m s) f))
    (si' : Inside z m a h c o R i (stem z m h c y' (powZ z m t) f')) :
    Can z m a h c o R (tip c x i (powZ z m t)) := by
  obtain ⟨L,li,lg,lx,lc⟩ := scaledHit hz hm t ok yc xy xc si
  obtain ⟨J,ji,jg,jx,jc⟩ := scaledHit hz hm s ok' yc' xy' xc si'
  rw [if_pos hit] at lx
  rw [if_neg miss] at jx
  apply pairedTip hz ha ij xc li ji lx (by rw [jx]; exact ⟨0,by rw [Int.mul_zero,hz.zero]⟩) lg jg
  rw [lc,jc,powZ_mul hz hm,powZ_mul hz hm,show t-h+s=s-h+t by omega,subS]
  exact ⟨0,by rw [Int.mul_zero,hz.zero]⟩


/-- The spare label y is assigned to the same axis as an active pivot.
Only that axis and j need nonzero ordinary corrections. -/
theorem buildRich (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A)
    (nd : S.Nodup)
    (cost : PackedCost a h S (fun i => (h:Int)-a i))
    (xc : ∀ i ∈ S, x i ≠ c) (place : ∀ i ∈ S, o (x i) = i)
    (y : X) (yc : y ≠ c) (spare : ∀ i ∈ S, x i ≠ y)
    (sy : o y ∈ S) (j : A) (sj : j ∈ S) (ne : o y ≠ j) :
    Sound z m a h c o := by
  let i := o y
  let f := fun k u => (k = i ∧ ∃ l ∈ S, l ≠ i ∧ x l = u) ∨
    (k = j ∧ (u = x i ∨ u = y))
  let t := fun k => (h:Int)-a k
  apply buildSeeds (f:=f) (t:=t) hz xc place y (powZ z m (t i))
    (fun _ => False) spare
  intro R act extra
  have hi : f j (x i) := .inr ⟨rfl,.inl rfl⟩
  have hy : f j y := .inr ⟨rfl,.inr rfl⟩
  have miss : ¬ f i y := by
    rintro (⟨_,l,hl,_,eq⟩|⟨eq,_⟩)
    · exact spare l hl eq
    · exact ne eq
  have fj (u) : f j u ↔ u = x i ∨ u = y := by simp [f,ne.symm]
  refine ⟨forkAtom hz hm nd cost xc yc spare sy sj ne miss fj act (extra yc),?_,?_⟩
  · intro l hl
    by_cases li : l = i
    · subst l
      exact crossTip hz hm ha ne (Int.le_refl _) (Int.le_refl _)
        (xc _ sj) (separateOwner place sy sj ne) (xc _ sy) yc (spare _ sy)
        hi (fun bad => bad) (act _ sj) (extra yc)
    have hit : f i (x l) := .inl ⟨rfl,l,hl,li,rfl⟩
    exact forkTip hz hm ha li (Int.le_refl _) (xc _ sy) (separateOwner place hl sy li)
      (xc _ hl) yc (spare _ hl) hit (fun bad => bad) (act _ sy) (extra yc)
  · intro _
    exact crossTip hz hm ha ne (Int.le_refl _) (Int.le_refl _)
      (xc _ sj) (spare _ sj).symm yc (xc _ sy) (spare _ sy).symm
      hy miss (act _ sj) (act _ sy)

theorem buildSpare (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A)
    {labels : List X} (ln : (c::labels).Nodup)
    (dif : ∃ i ∈ labels.map o, ∃ j ∈ labels.map o, i ≠ j)
    (nd : S.Nodup) (lt : S.length < labels.length)
    (cost : PackedCost a h S (fun i => (h:Int)-a i))
    (xc : ∀ i ∈ S, x i ≠ c) (place : ∀ i ∈ S, o (x i) = i) :
    Sound z m a h c o := by
  obtain ⟨skip,nl⟩ := List.nodup_cons.mp ln
  have ordinary (u) (hu : u ∈ labels) : u ≠ c := fun eq => skip (eq ▸ hu)
  by_cases extra : ∃ y ∈ labels, o y ∉ S
  · obtain ⟨y,hy,miss⟩ := extra
    have neq (i) (hi : i ∈ S) : i ≠ o y := fun eq => miss (eq ▸ hi)
    have free (i) (hi : i ∈ S) : x i ≠ y :=
      fun eq => neq i hi ((place i hi).symm.trans (congrArg o eq))
    let g := fun u => ∃ i ∈ S, x i = u
    apply buildSeeds (t:=fun i => (h:Int)-a i) (f:=fun _ _ => False) hz xc place y 0 g free
    intro R act extra
    refine ⟨bareAtom hz hm nd cost xc place act,?_,?_⟩
    · intro i hi
      exact receiverTip hz hm ha (neq i hi) (ordinary y hy) (free i hi) (xc i hi)
        ⟨i,hi,rfl⟩ (extra (ordinary y hy))
    intro _
    exact .pay fun w => by simp only [tip,subS,ite_self]; exact payZero hz
  have sub (i) (hi : i ∈ labels.map o) : i ∈ S := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    exact Classical.byContradiction fun bad => extra ⟨u,hu,bad⟩
  have spare : ∃ y ∈ labels, y ∉ S.map x := by
    apply Classical.byContradiction
    intro no
    have bound := Strip.count (ys:=S.map x) nl (fun y hy =>
      Classical.byContradiction fun bad => no ⟨y,hy,bad⟩)
    rw [List.length_map] at bound; omega
  obtain ⟨y,hy,miss⟩ := spare
  have free (i) (hi : i ∈ S) : x i ≠ y := fun eq => miss (List.mem_map.mpr ⟨i,hi,eq⟩)
  have ymem := sub (o y) (List.mem_map.mpr ⟨y,hy,rfl⟩)
  obtain ⟨i,hi,j,hj,ne⟩ := dif
  by_cases yi : o y = i
  · exact buildRich hz hm ha nd cost xc place y (ordinary y hy) free ymem j
      (sub j hj) (fun eq => ne (yi.symm.trans eq))
  · exact buildRich hz hm ha nd cost xc place y (ordinary y hy) free ymem i
      (sub i hi) yi

end Layer.Pure
