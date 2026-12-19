import AlphabetPivot

/-! Contractions for pure single-star support. Each non-pivot row can
be cleared of its one possible ordinary tail before the contraction.
The unnormalised row retains the product of the pivot coefficients. -/

namespace Layer
open Diagonal Diagonal.Laws Bands Star
open scoped Classical
variable {A X K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {s : Scale K} {b : Budget A} {H : Int} {c : X} {T : Tensor A X K}
variable {l : List X} {al S : List A} {bs : List (Piece A X K)}
variable {B : Bench s b H c T bs l al} {y : A → X}

private noncomputable def cleared (B : Bench s b H c T bs l al) (y : A → X) (i j : A)
    (x : X) : K :=
  if j = i then B.S i x else
  B.S j (y j) * B.R j (y i) x - B.R j (y i) (y j) * B.S j x

variable (p : Pick B S y) (only : ∀ i t, B.piv i t → t = y i)
variable {i j : A} (hi : i ∈ S)

include p hi in
private theorem clearedKill (j : A) : Perp (c::l) (factors bs j) (cleared B y i j) := by
  unfold cleared
  by_cases eq : j = i
  · subst j; simpa only [if_pos rfl] using B.starKill i
  · simp only [if_neg eq]
    exact subPerp (scalePerp ((B.fr j).kill _ (B.other (p.piv _ hi) _ eq)) _)
      (scalePerp (B.starKill _) _)

include p hi in
private theorem atT (j : A) : cleared B y i j (y i) = B.S j (y j) := by
  by_cases eq : j = i
  · subst j; simp [cleared]
  · have free := B.other (p.piv _ hi) _ eq
    rw [cleared,if_neg eq,B.unit free,B.inactive free,mulO,mulZ,subZ]

include p hi in
private theorem atC (ji : j ≠ i) :
    cleared B y i j c = 0 - B.R j (y i) (y j) := by
  have free := B.other (p.piv _ hi) _ ji
  have zero : B.R j (y i) c = 0 := by
    rw [Bench.R,(B.fr j).coeff _ (List.mem_cons_of_mem c free) _ (by simp),
      if_neg (Ne.symm (p.piv _ hi).1)]
  rw [cleared,if_neg ji,zero,B.starUnit,mulZ,mulO]

include p hi in
private theorem atCLevel (ji : j ≠ i) : Level s H (cleared B y i j c) := by
  rw [atC p hi ji]
  apply (s.zero _).sub
  by_cases hj : j ∈ S
  · exact B.tail (B.other (p.piv _ hi) _ ji) _ (fun eq =>
      ji (B.unique (p.piv _ hj) (eq.symm ▸ p.piv _ hi)))
  · have yc : y j = c := Classical.byContradiction (fun n => hj ((p.ord j).mpr n))
    rw [yc]; exact B.tail (B.other (p.piv _ hi) _ ji) _ (Ne.symm (p.piv _ hi).1)

include p hi in
private theorem absentC (miss : j ∉ S) : cleared B y i j c = 0 := by
  have ji : j ≠ i := fun e => miss (e.symm ▸ hi)
  have yc : y j = c := Classical.byContradiction (fun n => miss ((p.ord j).mpr n))
  have free := B.other (p.piv _ hi) _ ji
  rw [atC p hi ji,yc,Bench.R,(B.fr j).coeff _ (List.mem_cons_of_mem c free) _ (by simp),
      if_neg (Ne.symm (p.piv _ hi).1),subS]

include p hi only in
private theorem liveCell (j : A) (x : X) (live : cleared B y i j x ≠ 0) :
    x = y i ∨ x = c := by
  by_cases xc : x = c
  · exact .inr xc
  left
  by_cases ji : j = i
  · subst j
    simp only [cleared,if_pos rfl] at live
    exact only _ _ (B.hit (List.mem_cons_self ..) xc live)
  apply Classical.byContradiction
  intro diff
  by_cases eq : x = y j
  · subst x
    apply live
    rw [cleared,if_neg ji,mulC,subS]
  have f : x ∈ (B.fr j).free := Classical.byContradiction
    (fun no => eq (only j x ⟨xc,no⟩))
  have no : B.R j (y i) x = 0 := by
    rw [Bench.R,(B.fr j).coeff _ (List.mem_cons_of_mem _ (B.other (p.piv _ hi) _ ji))
      _ (List.mem_cons_of_mem _ f),if_neg diff]
  exact live (by rw [cleared,if_neg ji,no,B.inactive f,mulZ,mulZ,subS])

variable (off : ∀ v, ∀ i j, v i ≠ v j → ¬ Solo c v → Level s H (T v))
include B off in
omit [Laws K] in
private theorem monochrome {u : A → X} {t : X} (tc : t ≠ c)
    (same : ∀ j, u j = t ∨ u j = c) (i j : A) (diff : u i ≠ u j) :
    Level s H (T u) := by
  by_cases solo : Solo c u
  · obtain ⟨k,ek,rest⟩ := solo
    apply B.off u i j diff
    intro allow
    exact allow.2 k ek t tc (fun a ne => (same a).resolve_right (rest a ne))
  · exact off u i j diff solo

include p hi only in
private theorem outside {u : A → X} (live : ∀ j, cleared B y i j (u j) ≠ 0)
    {j : A} (hj : j ∉ S) : u j = y i :=
  (liveCell p only hi j _ (live j)).resolve_right (fun eq =>
    live j (by rw [eq,absentC p hi hj]))

include p only hi off in
private theorem mixed {u : A → X} (live : ∀ j, cleared B y i j (u j) ≠ 0)
    (miss : ∃ j, j ∉ S) (diff : u ≠ (fun _ => y i)) : Level s H (T u) := by
  obtain ⟨a,na⟩ := miss
  have ux := outside p only hi live na
  obtain ⟨v,hv⟩ := Classical.not_forall.mp
    (show ¬∀ k, u k = u a from fun eq => diff (funext fun k => (eq k).trans ux))
  exact monochrome (B:=B) off (p.piv i hi).1 (fun k => liveCell p only hi k _ (live k)) v a hv

include p hi only in
private theorem shrink {u : A → X} (live : ∀ j, cleared B y i j (u j) ≠ 0) :
    prod (fun j => cleared B y i j (u j)) al =
    prod (fun j => cleared B y i j (u j)) S := by
  apply restrictProd B.sh.nd p.nd (fun j _ => B.sh.all j)
  intro j _ hj
  have yc : y j = c := Classical.byContradiction (fun n => hj ((p.ord j).mpr n))
  rw [outside p only hi live hj,atT p hi,yc,B.starUnit]

include p hi in
private theorem diagonal :
    prod (fun j => cleared B y i j (y i)) al = prod (fun j => B.S j (y j)) S := by
  simp only [atT p hi]
  apply restrictProd B.sh.nd p.nd (fun j _ => B.sh.all j)
  intro j _ hj
  have yc : y j = c := Classical.byContradiction (fun n => hj ((p.ord j).mpr n))
  rw [yc,B.starUnit]

/-- Once every ordinary label has a pivot, clearing the other rows
forces at least one of the selected coefficients into the error ideal. -/
theorem Bench.clean (B : Bench s b H c T bs l al) {S : List A} {y : A → X}
    (p : Pick B S y) (only : ∀ i t, B.piv i t → t = y i) (miss : ∃ j, j ∉ S)
    (off : ∀ v, ∀ i j, v i ≠ v j → ¬ Solo c v → Level s H (T v))
    : ∃ j ∈ S, Level s H (B.S j (y j)) := by
  apply Classical.byContradiction
  intro no
  have bad j (hj : j ∈ S) := fun h => no ⟨j,hj,h⟩
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ p.non
  obtain ⟨u,x,px,safe,low,_⟩ := alphabetNorm B (p.piv _ hi).1 (bad i hi)
  rw [only i _ px] at low
  let a := fun k => Classical.choose (divide _ 1 (p.live k))
  have inv (k) : a k * B.S k (y k) = 1 := (Classical.choose_spec (divide _ 1 (p.live k))).symm
  let sc := fun k => if k = i then u else a k
  let w := fun k t => sc k * cleared B y i k t
  have kill (k) : Perp (c::l) (factors bs k) (w k) := scalePerp (clearedKill p hi k) _
  have unit (k) (ki : k ≠ i) : w k (y i) = 1 := by
    simp only [w,sc,if_neg ki,atT p hi,inv]
  have reg (k t) : Level s 0 (w k t) := by
    by_cases ki : k = i
    · subst k
      simp only [w,sc,cleared,if_pos rfl]
      exact safe t
    by_cases dead : cleared B y i k t = 0
    · simp only [w,dead,mulZ]; exact s.zero _
    rcases liveCell p only hi k t dead with eq|eq
    · rw [eq,unit k ki]; exact s.one
    subst t
    have hk : k ∈ S := Classical.byContradiction fun n => dead (absentC p hi n)
    simp only [w,sc,if_neg ki]
    have tmp := less_inv B.top (bad k hk) (inv k)
    obtain ⟨r,sr,eq⟩ := lvl_iff.mp (atCLevel p hi ki)
    rw [eq,← mulA]
    exact s.safe (Safe.mul (fun _ h => s.e.mul tmp h) sr)
  have main := B.test w kill (fun _ => y i) H (by
    intro v diff live
    have nz (k) : cleared B y i k (v k) ≠ 0 := by
      intro eq
      apply live k
      simp only [w,eq,mulZ]
    exact (mixed p only hi off nz miss diff).times (levelProd _ _ (fun k _ => reg k _)))
  rw [prodSingle al B.sh.nd B.sh.all _ i unit] at main
  apply low
  simpa only [w,sc,cleared,if_pos rfl] using B.readDiagonal main

/-- Sum the signed levels of the projection coefficients without truncating
individual budgets at the precision. -/
theorem signedBound (s : Scale K) (H : Int) (a : A → Nat) (f : A → K) (xs : List A)
    (low : ∀ i ∈ xs, Level s (H-a i) (f i)) :
    Level s ((xs.length:Int)*H - total a xs) (prod f xs) := by
  induction xs with
  | nil => simpa [prod,total] using s.one
  | cons i xs ih =>
    rw [List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul,total,
        Int.natCast_add]
    exact ((low i (by simp)).mul (ih (fun j hj => low j (List.mem_cons_of_mem _ hj)))).down
      (by omega)

/-- A cleared contraction can also use a different exponent on each axis.
Only the distinguished row needs to allow for its unit star coefficient. -/
theorem Bench.weightedContract (B : Bench s b H c T bs l al) {S : List A} {y : A → X}
    (p : Pick B S y) (only : ∀ i t, B.piv i t → t = y i) (miss : ∃ j, j ∉ S)
    (off : ∀ v, ∀ i j, v i ≠ v j → ¬ Solo c v → Level s H (T v))
    {i : A} (hi : i ∈ S) (a : A → Nat) (cap : H ≤ a i)
    (low : ∀ k ∈ S, Level s (H-a k) (B.S k (y k))) :
    Level s (H + ((S.length:Int)*H - total a S)) (prod (fun k => B.S k (y k)) S) := by
  have main := B.test (cleared B y i) (clearedKill p hi) (fun _ => y i)
    (H + ((S.length:Int)*H - total a S)) (by
      intro u diff live
      rw [shrink p only hi live]
      apply (mixed p only hi off live miss diff).mul
      apply signedBound s H a
      intro k hk
      rcases liveCell p only hi k _ (live k) with eq | eq
      · rw [eq,atT p hi]; exact low _ hk
      rw [eq]
      by_cases ki : k = i
      · subst k; rw [cleared,if_pos rfl,B.starUnit]; exact s.one.down (by omega)
      exact (atCLevel p hi ki).down (by omega))
  rw [diagonal p hi] at main
  exact B.readDiagonal main

end Layer
