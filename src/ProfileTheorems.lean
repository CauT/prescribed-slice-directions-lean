import FixedFour
import FixedWitness
import FixedObstruction
import MaximalSupport
import BuildMain
import PureBuild

/-! Exact profile theorems for d axes and n labels.
The optimization is over pairs Z,G. Each direction test has its own
existential witnesses. All field and integer hypotheses are explicit. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat}

variable {B : Budget (Fin d)} {c : Fin n} {slots : List (Fin d)} {a b : Nat}
variable {Z G : Tensor (Fin d) (Fin n) K}

/-- Exact classification at n-1 slices. The list prescribes every direction,
including repetitions. The witness realizes the prescribed order. -/
theorem directionClassification (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : 2 ≤ n) (B : Budget (Fin d)) (c : Fin n)
    (len : slots.length = n-1) :
    (∃ Z G : Tensor (Fin d) (Fin n) K, Supported z m B h c Z G ∧
      Realizes slots Z ∧ Minimum (n-1) Z) ↔ Pattern B h slots := by
  constructor
  · rintro ⟨Z,G,ok,rep,_⟩
    exact (patternOf hz hm hh hd ((support_iff hz hd).mpr ok) rep (by omega)).2
  · intro yes
    obtain ⟨Z,G,ok,rep⟩ := realizePattern hz hm hh hd hn c len yes
    have supp := (support_iff hz hd).mp ok
    exact ⟨Z,G,supp,rep,len ▸ rep.uses,profileLower hz hm hh hd supp⟩

/-- The same statement on the original two-budget support predicate. -/
theorem sharpDirections (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : 2 ≤ n) (a b : Nat) (c : Fin n) (len : slots.length = n-1) :
    (∃ Z G : Tensor (Fin d) (Fin n) K, SplitOnSupport z m a b h c Z G ∧
      Realizes slots Z ∧ Minimum (n-1) Z) ↔
    if numAxes slots = 1 then h ≤ b else
      h ≤ a+b ∨ (d < n ∧ d-1 ≤ numAxes slots ∧ (h-a)*(d-1) ≤ a) := by
  have eq := (directionClassification hz hm hh hd hn (splitBudget d a b) c len).trans
    (splitDirections hd hn len)
  apply Iff.trans _ eq
  apply exists_congr; intro Z
  apply exists_congr; intro G
  exact and_congr (splitSupport hz hd) Iff.rfl

theorem exactDirections (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : 2 ≤ n) (B : Budget (Fin d)) (c : Fin n)
    {r : Nat} (pos : 1 ≤ r) (bound : r ≤ d) (labels : r ≤ n-1) :
    (∃ slots : List (Fin d), slots.length = n-1 ∧ numAxes slots = r ∧
       ∃ Z G : Tensor (Fin d) (Fin n) K, Supported z m B h c Z G ∧
         Realizes slots Z ∧ Minimum (n-1) Z) ↔
    if r = 1 then ∃ i, h ≤ B (· = i)
    else ∃ S : List (Fin d), S.Nodup ∧ S ≠ [] ∧ S.length < d ∧
          S.length ≤ r ∧ Fits B h (n-1) S := by
  rw [← countDirections pos bound labels]
  exact exists_congr fun slots => and_congr_right fun e => and_congr_right fun _ =>
    directionClassification hz hm hh hd hn B c e

/-- One witness works for every profile and for the pure model. -/
theorem diagonalTensor (hz : IntegerMap z) (hd : 3 ≤ d) (B : Budget (Fin d))
    (a : Nat) (c : Fin n) (m : Int) (h : Nat) :
    ∃ Z G : Tensor (Fin d) (Fin n) K, Uses n Z ∧ Supported z m B h c Z G ∧
      SingleSupport z m a h c Z G := by
  obtain ⟨Z,G,grid,diag,off⟩ := diagonalPair hz hd n m h
  exact ⟨Z,G,alongRows hd Z,⟨grid,diag,fun y i j ne nz => False.elim (off y i j ne nz)⟩,
    (pure_iff hz hd).mpr ⟨grid,diag,fun y i j ne nz => False.elim (off y i j ne nz)⟩⟩

/-- A universal lower bound over the admissible pairs, attained by a pair. -/
def Opt (z : Int → K) (m : Int) (B : Budget (Fin d)) (h : Nat) (c : Fin n) (r : Nat) : Prop :=
  (∀ Z G : Tensor (Fin d) (Fin n) K, Supported z m B h c Z G → ∀ k, Uses k Z → r ≤ k) ∧
  ∃ Z G : Tensor (Fin d) (Fin n) K, Supported z m B h c Z G ∧ Minimum r Z

theorem minimumOf (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : 2 ≤ n) (c : Fin n) {P : Prop} [Decidable P]
    (pass : (∃ slots : List (Fin d), slots.length = n-1 ∧ Pattern B h slots) ↔ P) :
    Opt z m B h c (if P then n-1 else n) := by
  obtain ⟨Z,G,_,ok,_⟩ := diagonalTensor hz hd B 0 c m h
  exact minimumByDirections hd ⟨Z,G,ok⟩ (fun _ _ => profileLower hz hm hh hd)
    (fun _ => directionClassification hz hm hh hd hn B c) pass

theorem profileMinimum (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : 2 ≤ n) (B : Budget (Fin d)) (c : Fin n) :
    Opt z m B h c (if Possible B h n then n-1 else n) :=
  minimumOf hz hm hh hd hn c (possible_iff hd hn)

/-- Beyond d labels the cut-off has no adjacency term, even without
symmetry under axis permutations. -/
theorem stableMinimum (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : d < n) (B : Budget (Fin d)) (c : Fin n) :
    let pass := ∃ S : List (Fin d), S.Nodup ∧ S ≠ [] ∧ S.length < d ∧
      total (delta B h) S ≤ B (· ∈ S)
    Opt z m B h c (if pass then n-1 else n) :=
  minimumOf hz hm hh hd (by omega) c
    ((possible_iff hd (by omega)).trans (possible_stable hd hn))

/-- Count redistribution preserves existence. The witnesses for the two
lists need not be the same tensors. -/
theorem redistribute (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : 2 ≤ n) (B : Budget (Fin d)) (c : Fin n)
    {other : List (Fin d)} (len : slots.length = n-1) (len' : other.length = n-1)
    (same : ∀ i, i ∈ slots ↔ i ∈ other) :
    (∃ Z G : Tensor (Fin d) (Fin n) K, Supported z m B h c Z G ∧
      Realizes slots Z ∧ Minimum (n-1) Z) ↔
    (∃ Z G : Tensor (Fin d) (Fin n) K, Supported z m B h c Z G ∧
      Realizes other Z ∧ Minimum (n-1) Z) := by
  rw [directionClassification hz hm hh hd hn B c len,
    directionClassification hz hm hh hd hn B c len']
  exact sameDirections (len.trans len'.symm) same

theorem stratifiedMinimum (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : 2 ≤ n) (b : Nat → Nat) (c : Fin n) :
    Opt z m (countBudget d b) h c (if h ≤ _root_.Profile.threshold d n b then n-1 else n) :=
  minimumOf hz hm hh hd hn c (count_iff hd hn)

/-- For a fixed mixed list, the second regime only needs a forest of stars.
The budget pays for the heaviest edge of each component. -/
theorem forestDirections (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : 2 ≤ n) (B : Budget (Fin d)) (c : Fin n)
    (len : slots.length = n-1) (mix : ∃ i ∈ slots, ∃ j ∈ slots, i ≠ j) :
    (∃ Z G : Tensor (Fin d) (Fin n) K, Supported z m B h c Z G ∧
      Realizes slots Z ∧ Minimum (n-1) Z) ↔
    ∃ S : List (Fin d), S.Nodup ∧ S ≠ [] ∧ (∃ i, i ∉ S) ∧ (∀ i ∈ S, i ∈ slots) ∧
      ((S.length < n-1 ∧ total (delta B h) S ≤ B (· ∈ S)) ∨
       (S.length = n-1 ∧ ∃ w, Forest B h (fun _ _ => True) S w ∧
         total (delta B h) S + w ≤ B (· ∈ S))) := by
  rw [directionClassification hz hm hh hd hn B c len, Pattern, or_iff_right ifMixed, and_iff_right mix]
  apply exists_congr; intro S
  apply and_congr_right; intro nd
  rw [Fits,len,forest_iff nd]
where
  ifMixed : ¬ (∃ i ∈ slots, (∀ j ∈ slots, j = i) ∧ h ≤ B (· = i)) := by
    obtain ⟨x,hx,y,hy,ne⟩ := mix
    rintro ⟨i,_,same,_⟩
    exact ne ((same x hx).trans (same y hy).symm)

/-- Each possible jump occurs for one fixed sequence of budgets. At the
first failing precision for n labels, n+1 labels can still save a slice. -/
theorem jumpWitness (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 3 ≤ d)
    (hn : 2 ≤ n) (untilD : n ≤ d) (c : Fin n) (c' : Fin (n+1)) :
    let b := _root_.Profile.jumps d
    let h := _root_.Profile.threshold d n b + 1
    Opt z m (countBudget d b) h c n ∧ Opt z m (countBudget d b) h c' n := by
  let b := _root_.Profile.jumps d
  let h := _root_.Profile.threshold d n b + 1
  have pos : 1 ≤ h := Nat.succ_pos _
  have low : ¬ h ≤ _root_.Profile.threshold d n b := Nat.not_succ_le_self _
  have high : h ≤ _root_.Profile.threshold d (n+1) b := (_root_.Profile.all_jumps hd hn).mpr untilD
  have left := stratifiedMinimum hz hm pos hd hn b c
  have right := stratifiedMinimum hz hm pos hd (by omega : 2 ≤ n+1) b c'
  rw [if_neg low] at left
  rw [if_pos high] at right
  exact ⟨left,right⟩


/-- A single bound is available for all labels and all choices of
the distinguished coordinate, since the set of axis predicates is finite. -/
theorem budgetBound (B : Budget (Fin d)) : ∃ R, ∀ S, B S ≤ R := by
  have props : Tabulate.FiniteList Prop := by
    apply Tabulate.fromCover [True,False]
    intro P
    by_cases hp : P
    · exact List.mem_cons.mpr (.inl (propext (iff_true_intro hp)))
    · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (propext (iff_false_intro hp))))
  obtain ⟨sets,_,all⟩ := Tabulate.arrow (Tabulate.fin d) props
  exact ⟨total B sets,fun S => leTotal B (all S)⟩

/-- Above twice a common budget bound all admissible tensors have
full slice rank, uniformly in the number of labels. -/
theorem fullAbove (hz : IntegerMap z) (hm : 2 ≤ m)
    (hd : 3 ≤ d) (hn : 2 ≤ n) {R : Nat} (cap : ∀ S, B S ≤ R) (high : 2*R < h)
    (ok : Supported z m B h c Z G) : Minimum n Z := by
  have noList : ¬ ∃ L : List (Fin d), L.length = n-1 ∧ Pattern B h L := by
    rintro ⟨L,_,(⟨i,_,_,bound⟩|⟨_,S,_,ne,_,_,pass⟩)⟩
    · have := cap (· = i)
      omega
    cases S with
    | nil => contradiction
    | cons i S =>
      have lim := cap (· ∈ i::S)
      have big : R < delta B h i := by
        have := cap (fun j => j ≠ i)
        unfold delta one
        omega
      rcases pass with ⟨_,lo⟩|⟨_,t,lo,ok'⟩
      · rw [total] at lo
        omega
      · have := (ok' i (by simp)).1
        rw [total] at lo
        omega
  have opt := minimumOf (B:=B) hz hm (by omega : 1 ≤ h) hd hn c (iff_false_intro noList)
  exact ⟨alongRows hd Z,opt.1 Z G ok⟩

/-- Counts are interchangeable over the class but need not be so for a
particular tensor. The same sharp example works at every base m ≥ 2. -/
theorem fixedPureThree (hz : IntegerMap z) (hm : 2 ≤ m) :
    ∃ (Z G : Tensor (Fin 3) (Fin 4) K) (β : K),
      AxisSupport z m (fun _ => 4) 6 3 Z G ∧
      Realizes [0,0,1] Z ∧ Minimum 3 Z ∧
      TwoSections Z (z (m^2)) β ∧ z (m^4) * β = 1 ∧
      (∀ L : List (Fin 3), L.Perm [0,1,1] → ¬ Realizes L Z) ∧
      ∃ Z' G', Z' ≠ Z ∧ AxisSupport z m (fun _ => 4) 6 3 Z' G' ∧
        Realizes [0,1,1] Z' ∧ Minimum 3 Z' := by
  have hd : 3 ≤ 3 := by decide
  have hh : 1 ≤ 6 := by decide
  obtain ⟨Z,G,β,legal,first,rows,unit⟩ := fixedPureWitness hz hm
  have ok := (axisSupport_uniform 4).mpr legal
  have hb : β ≠ 0 := by
    intro eq
    rw [eq,mulZ] at unit
    exact Laws.ne unit.symm
  have no := twoSectionsObstruct rows hb
  have opt : Minimum 3 Z := ⟨first.uses,profileLower hz hm hh hd (axisSupported ok)⟩
  have change := axisRedistribute (slots:=[0,0,1]) (other:=[0,1,1]) hz hm hh hd
    (show 2 ≤ 4 by decide) (fun _ => 4) 3 rfl rfl (by intro i; simp)
  obtain ⟨Z',G',good,second,best⟩ := change.mp ⟨Z,G,ok,first,opt⟩
  exact ⟨Z,G,β,ok,first,opt,rows,unit,fun _ perm r => no (r.reorder perm),
    Z',G',fun e => no (e ▸ second),good,second,best⟩

/-- Forgetting the single-star condition recovers the general example. -/
theorem fixedThree (hz : IntegerMap z) (hm : 2 ≤ m) :
    ∃ (Z G : Tensor (Fin 3) (Fin 4) K) (β : K),
      Supported z m (splitBudget 3 4 0) 6 3 Z G ∧
      Realizes [0,0,1] Z ∧ Minimum 3 Z ∧
      TwoSections Z (z (m^2)) β ∧ z (m^4) * β = 1 ∧
      (∀ L : List (Fin 3), L.Perm [0,1,1] → ¬ Realizes L Z) ∧
      ∃ Z' G', Z' ≠ Z ∧ Supported z m (splitBudget 3 4 0) 6 3 Z' G' ∧
        Realizes [0,1,1] Z' ∧ Minimum 3 Z' := by
  obtain ⟨Z,G,b,ok,first,opt,rows,unit,no,T,H,ne,good,second,best⟩ := fixedPureThree hz hm
  have forget {X Y : Tensor (Fin 3) (Fin 4) K}
      (p : AxisSupport z m (fun _ => 4) 6 3 X Y) :
      Supported z m (splitBudget 3 4 0) 6 3 X Y := by
    have hd : 3 ≤ 3 := by decide
    exact (splitSupport hz hd).mp ((pure_iff hz hd).mpr ((axisSupport_uniform 4).mp p)).1
  exact ⟨Z,G,b,forget ok,first,opt,rows,unit,no,T,H,ne,forget good,second,best⟩

/-- With four axes the same M supports both patterns if the error
can vary, even though one fixed Z rules out every reversed order. -/
theorem fixedFourSameM (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    {B : Budget (Fin 4)} (room : h ≤ B (· = 0)) :
    ∃ Z G Z' G' : Tensor (Fin 4) (Fin 4) K,
      Supported z m B h 3 Z G ∧ Supported z m B h 3 Z' G' ∧
      (∀ w, Z w + G w = Z' w + G' w) ∧ Z' ≠ Z ∧
      Realizes [0,0,1] Z ∧ Minimum 3 Z ∧
      (∀ L : List (Fin 4), L.Perm [0,1,1] → ¬ Realizes L Z) ∧
      Realizes [0,1,1] Z' ∧ Minimum 3 Z' := by
  have hd : 3 ≤ 4 := by decide
  obtain ⟨Z,G,T,H,v,w,same,pos,neg,rev⟩ := fixedFour hz hm hh room
  have ok := (support_iff hz hd).mp v
  have ok' := (support_iff hz hd).mp w
  have low {U V : Tensor (Fin 4) (Fin 4) K} (s : Supported z m B h 3 U V) :=
    profileLower hz hm hh hd s
  exact ⟨Z,G,T,H,ok,ok',same,fun e => neg (e ▸ rev),pos,
    ⟨pos.uses,low ok⟩,fun _ perm r => neg (r.reorder perm),rev,⟨rev.uses,low ok'⟩⟩

end Layer
