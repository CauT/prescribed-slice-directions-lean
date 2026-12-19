import BuildSeeds
import LayerOwner
/-! Construct a tensor with the prescribed list of directions. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat} {c : X}
variable {b : Budget A} {o : X → A} {R : X → X → K}
variable {T U : Tensor A X K}

variable {S slots : List A} {labels : List X} {x : A → X} {t : A → Nat}

omit [Laws K] [Add K] [Sub K] [OfNat K 0] [OfNat K 1] [Mul K] in
theorem capCost (h : Nat) (t : A → Nat) (l : List A) :
    total (fun i => min (t i) h) l ≤ total t l :=
  graphMonoTotal fun _ _ => Nat.min_le_left _ _

theorem buildFull (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A)
    (nd : S.Nodup) (sn : S ≠ []) (out : ∃ i, i ∉ S)
    (cost : total t S ≤ b (· ∈ S))
    (xc : ∀ i ∈ S, x i ≠ c) (place : ∀ i ∈ S, o (x i) = i)
    (ok : ∀ i ∈ S, delta b h i ≤ t i ∧ ∃ j ∈ S, i ≠ j ∧ h ≤ t i + t j + two b i j) :
    Sound z m b h c o := by
  have choose (i : A) : ∃ j, i ∈ S → j ∈ S ∧ i ≠ j ∧ h ≤ t i + t j + two b i j := by
    by_cases hi : i ∈ S
    · obtain ⟨j,mem⟩ := (ok i hi).2
      exact ⟨j,fun _ => mem⟩
    · exact ⟨i,fun e => False.elim (hi e)⟩
  let send := fun i => Classical.choose (choose i)
  apply buildRoute hz hm ha nd sn out (Nat.le_trans (capCost h t S) cost)
    (fun i _ => Nat.min_le_right _ _) xc place c xc send
  intro i hi
  obtain ⟨hj,ij,le⟩ := Classical.choose_spec (choose i) hi
  have lo := (ok i hi).1
  change h ≤ t i + t (send i) + two b i (send i) at le
  exact ⟨by unfold delta at *; omega,ij,.inl ⟨hj,by omega⟩⟩

theorem buildFree (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A)
    (ln : (c::labels).Nodup) (dif : ∃ i ∈ labels.map o, ∃ j ∈ labels.map o, i ≠ j)
    (nd : S.Nodup) (sn : S ≠ []) (out : ∃ i, i ∉ S)
    (lt : S.length < labels.length) (cost : total (delta b h) S ≤ b (· ∈ S))
    (xc : ∀ i ∈ S, x i ≠ c) (place : ∀ i ∈ S, o (x i) = i) :
    Sound z m b h c o := by
  obtain ⟨skip,nl⟩ := List.nodup_cons.mp ln
  have ordinary (u) (hu : u ∈ labels) : u ≠ c := fun eq => skip (eq ▸ hu)
  by_cases extra : ∃ y ∈ labels, o y ∉ S
  · obtain ⟨y,hy,miss⟩ := extra
    have neq (i) (hi : i ∈ S) : i ≠ o y := fun eq => miss (eq ▸ hi)
    have free (i) (hi : i ∈ S) : x i ≠ y :=
      fun eq => neq i hi ((place i hi).symm.trans (congrArg o eq))
    exact buildRoute hz hm ha nd sn out cost (fun _ _ => Nat.sub_le _ _) xc place y free
      (fun _ => o y) (fun i hi => ⟨Nat.le_refl _,neq i hi,.inr ⟨ordinary y hy,rfl⟩⟩)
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
  · exact buildRich hz hm ha nd sn out cost xc place y (ordinary y hy) free ymem j
      (sub j hj) (fun eq => ne (yi.symm.trans eq))
  · exact buildRich hz hm ha nd sn out cost xc place y (ordinary y hy) free ymem i
      (sub i hi) yi

theorem soundPattern (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A)
    (ln : (c::labels).Nodup) (ok : Pattern b h (labels.map o)) :
    Sound z m b h c o := by
  have sel (i) (hi : i ∈ labels.map o) : ∃ u, u ≠ c ∧ o u = i := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    exact ⟨u,fun e => (List.nodup_cons.mp ln).1 (e ▸ hu),rfl⟩
  rcases ok with ⟨i,hi,_,cost⟩ | ⟨dif,S,nd,sn,out,sub,fit⟩
  · obtain ⟨u,uc,rfl⟩ := sel i hi
    exact buildOne hz hm ha u uc cost
  have select (i) : ∃ u, i ∈ S → u ≠ c ∧ o u = i := by
    by_cases hi : i ∈ S
    · obtain ⟨u,info⟩ := sel i (sub i hi)
      exact ⟨u,fun _ => info⟩
    · exact ⟨c,fun p => False.elim (hi p)⟩
  let x := fun i => Classical.choose (select i)
  have xc (i) (hi : i ∈ S) : x i ≠ c := (Classical.choose_spec (select i) hi).1
  have place (i) (hi : i ∈ S) : o (x i) = i := (Classical.choose_spec (select i) hi).2
  rcases fit with ⟨lt,cost⟩ | ⟨_,t,cost,pair⟩
  · rw [List.length_map] at lt
    exact buildFree hz hm ha ln dif nd sn out lt cost xc place
  · exact buildFull hz hm ha nd sn out cost xc place pair

/-- Realize all slots of a feasible pattern. Only d ≥ 3 and the pattern
are needed for the construction. The positivity bounds on h and n match
the hypotheses on the necessary side. -/
theorem realizePattern {b : Budget (Fin d)} {slots : List (Fin d)}
    (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h) (hd : 3 ≤ d) (hn : 2 ≤ n)
    (c : Fin n) (len : slots.length = n-1) (ok : Pattern b h slots) :
    ∃ Z G : Tensor (Fin d) (Fin n) K, Valid z m b h c Z G ∧ Realizes slots Z := by
  clear hh hn
  obtain ⟨i,j,k,ij,ik,jk⟩ := threeAxes hd
  obtain ⟨labels,o,ln,all,rfl⟩ := chooseOwner hd c len
  obtain ⟨R,work⟩ := soundPattern hz hm (twoOthers i j k ij ik jk) ln ok
  exact finishBuild hz labels ln all i work
end Layer
