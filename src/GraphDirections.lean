import GraphMain

/-! Direction counts. The multiplicities of a nonempty support can be
redistributed freely. An arbitrary feasible set may be enlarged to any
admissible number of directions. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {d n N h a b r : Nat} {B : Budget (Fin d)}
variable {slots S : List (Fin d)}

/-- Distinct directions of a list of slices, in the ambient order. -/
def activeAxes (slots : List (Fin d)) :=
  (indices d).filter (fun i => decide (i ∈ slots))

def numAxes (slots : List (Fin d)) := (activeAxes slots).length

theorem active_mem (i : Fin d) : i ∈ activeAxes slots ↔ i ∈ slots := by
  simp [activeAxes,indices_mem]

theorem active_nodup (slots : List (Fin d)) : (activeAxes slots).Nodup :=
  List.Pairwise.filter _ (indices_nd _)

theorem axesCount_le (slots : List (Fin d)) : numAxes slots ≤ slots.length :=
  Strip.count (active_nodup slots) (fun i => (active_mem i).mp)

theorem axesCount_pos (non : slots ≠ []) : 1 ≤ numAxes slots := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ non
  exact List.length_pos_of_mem ((active_mem i).mpr hi)

theorem axesPair : 2 ≤ numAxes slots ↔ ∃ i ∈ slots, ∃ j ∈ slots, i ≠ j := by
  constructor
  · intro many
    obtain ⟨i,hi,j,hj,ne⟩ := graphSlotsPair (active_nodup slots) many
    exact ⟨i,(active_mem _).mp hi,j,(active_mem _).mp hj,ne⟩
  · rintro ⟨i,hi,j,hj,ne⟩
    exact graphSlotsLong (activeAxes slots) ((active_mem _).mpr hi) ((active_mem _).mpr hj) ne

theorem onlyAxis (i : Fin d) (hi : i ∈ slots) :
    numAxes slots = 1 ↔ ∀ j ∈ slots, j = i := by
  have pos := axesCount_pos (show slots ≠ [] from fun e => List.not_mem_nil i (e ▸ hi))
  constructor
  · intro one j hj
    exact Classical.byContradiction fun ne =>
      (show ¬ 2 ≤ numAxes slots by omega) (axesPair.mpr ⟨j,hj,i,hi,ne⟩)
  · intro all
    have lt : ¬ 2 ≤ numAxes slots := by
      intro many
      obtain ⟨u,hu,v,hv,diff⟩ := axesPair.mp many
      exact diff ((all u hu).trans (all v hv).symm)
    omega

theorem sameDirections {other : List (Fin d)}
    (len : slots.length = other.length) (same : ∀ i, i ∈ slots ↔ i ∈ other) :
    Pattern B h slots ↔ Pattern B h other := by
  simp only [Pattern,len,same]

/-- Add different axes until the desired size is reached. -/
private theorem growAxes (nd : S.Nodup) (lo : S.length ≤ r) (hi : r ≤ d) :
    ∃ U : List (Fin d), U.Nodup ∧ U.length = r ∧ ∀ i ∈ S, i ∈ U := by
  induction r with
  | zero =>
    exact ⟨S,nd,by omega,fun _ h => h⟩
  | succ m ih =>
    by_cases eq : S.length = m+1
    · exact ⟨S,nd,eq,fun _ h => h⟩
    obtain ⟨U,nu,len,sub⟩ := ih (by omega) (by omega)
    obtain ⟨z,mz⟩ := (properLength nu).mpr (by omega)
    exact ⟨z::U,List.nodup_cons.mpr ⟨mz,nu⟩,by simp [len],
      fun i hi => List.mem_cons_of_mem _ (sub i hi)⟩

private theorem fillSlots (nd : S.Nodup) (ne : S ≠ []) (le : S.length ≤ N) :
    ∃ slots, slots.length = N ∧ numAxes slots = S.length ∧
      ∀ i, i ∈ slots ↔ i ∈ S := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
  let slots := S ++ List.replicate (N-S.length) x
  have mem (i) : i ∈ slots ↔ i ∈ S := by
    rw [show slots = S ++ _ from rfl,List.mem_append,List.mem_replicate]
    exact ⟨fun h => h.elim id (fun e => e.2.symm ▸ hx),.inl⟩
  refine ⟨slots,by simp only [slots,List.length_append,List.length_replicate]; omega,?_,mem⟩
  exact Nat.le_antisymm
    (Strip.count (active_nodup slots) (fun i hi => (mem i).mp ((active_mem i).mp hi)))
    (Strip.count nd (fun i hi => (active_mem i).mpr ((mem i).mpr hi)))

theorem countDirections (pos : 1 ≤ r) (bound : r ≤ d) (labels : r ≤ N) :
    (∃ slots : List (Fin d), slots.length = N ∧ numAxes slots = r ∧ Pattern B h slots) ↔
      if r = 1 then ∃ i, h ≤ B (· = i)
      else ∃ S : List (Fin d), S.Nodup ∧ S ≠ [] ∧ S.length < d ∧
             S.length ≤ r ∧ Fits B h N S := by
  constructor
  · rintro ⟨slots,len,cnt,pat⟩
    rcases pat with ⟨i,hi,only,small⟩|⟨many,S,nd,ne,lt,sub,fit⟩
    · rw [if_pos (cnt.symm.trans ((onlyAxis i hi).mpr only))]
      exact ⟨i,small⟩
    · have two := axesPair.mpr many
      rw [if_neg (by omega)]
      have le : S.length ≤ numAxes slots :=
        Strip.count nd (fun i hi => (active_mem i).mpr (sub i hi))
      exact ⟨S,nd,ne,(properLength nd).mp lt,by omega,by rwa [← len]⟩
  · split
    · next hr =>
      rintro ⟨i,cap⟩
      obtain ⟨slots,len,cnt,mem⟩ := fillSlots (S:=[i]) (N:=N) (by simp) (by simp)
        (by simp; omega)
      have one : numAxes slots = 1 := cnt
      have mi := (mem i).mpr (by simp)
      exact ⟨slots,len,by omega,.inl ⟨i,mi,(onlyAxis i mi).mp one,cap⟩⟩
    · next hr =>
      rintro ⟨S,nd,ne,lt,le,fit⟩
      obtain ⟨U,nu,l,sub⟩ := growAxes nd le bound
      obtain ⟨slots,len,cnt,mem⟩ := fillSlots (N:=N) nu (fun e => by simp [e] at l; omega) (by omega)
      exact ⟨slots,len,by omega,.inr ⟨axesPair.mp (by omega),S,nd,ne,(properLength nd).mpr lt,
        fun i hi => (mem i).mpr (sub i hi),by rwa [len]⟩⟩


noncomputable def splitBudget (d a b : Nat) : Budget (Fin d) :=
  countBudget d (fun j => if j = d-1 then a else b)

private theorem split_singleton (hd : 3 ≤ d) (i : Fin d) :
    splitBudget d a b (· = i) = b := by
  rw [splitBudget,countBudget_single,if_neg (by omega)]

private theorem splitFits (hd : 3 ≤ d) (many : 2 ≤ N) (nd : S.Nodup) :
    Fits (splitBudget d a b) h N S ↔
      S.length ≤ N ∧
      (h-a)*S.length + (if S.length = N then h-b-(h-a)-(h-a) else 0) ≤
        (if S.length = d-1 then a else b) := by
  rw [splitBudget,fits_uniform nd many]
  simp only [if_true,if_pos rfl,if_neg (show d-2 ≠ d-1 by omega)]
  by_cases eq : S.length = N
  · rw [if_pos eq]
    omega
  · rw [if_neg eq]
    omega

theorem splitPattern (hd : 3 ≤ d) (hn : 2 ≤ n) (len : slots.length = n-1) :
    Pattern (splitBudget d a b) h slots ↔
      _root_.Profile.splitTest d n (numAxes slots) a b h := by
  have pos : slots ≠ [] := fun e => by simp [e] at len; omega
  have cnt := axesCount_pos pos
  have bound := axesCount_le slots
  unfold _root_.Profile.splitTest
  by_cases sing : numAxes slots = 1
  · rw [if_pos sing]
    constructor
    · rintro (⟨i,_,_,cap⟩|⟨many,_⟩)
      · rwa [split_singleton hd i] at cap
      · have := axesPair.mpr many; omega
    · intro small
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ pos
      exact .inl ⟨i,hi,(onlyAxis _ hi).mp sing,by rwa [split_singleton hd i]⟩
  rw [if_neg sing]
  have many : 2 ≤ n-1 := by omega
  constructor
  · rintro (⟨i,hi,only,_⟩|⟨_,U,nd,ne,miss,sub,fit⟩)
    · exact False.elim (sing ((onlyAxis i hi).mpr only))
    have lo : U.length ≠ 0 := fun e => ne (List.length_eq_zero.mp e)
    have le : U.length ≤ numAxes slots :=
      Strip.count nd (fun i hi => (active_mem i).mpr (sub i hi))
    rw [len,splitFits hd many nd] at fit
    exact ⟨U.length,by omega,(properLength nd).mp miss,le,fit.2⟩
  · rintro ⟨j,p,small,le,cost⟩
    let U := (activeAxes slots).take j
    have nd : U.Nodup := (List.take_sublist ..).nodup (active_nodup slots)
    have jl : U.length = j := by dsimp [U]; rw [List.length_take]; exact Nat.min_eq_left le
    refine .inr ⟨axesPair.mp (by omega),U,nd,fun e => by simp [e] at jl; omega,
      (properLength nd).mpr (by omega),
      fun i hi => (active_mem i).mp (List.mem_of_mem_take hi),?_⟩
    rw [len,splitFits hd many nd,jl]
    exact ⟨by omega,cost⟩

/-- Closed direction criterion in the original two-budget problem. -/
theorem splitDirections (hd : 3 ≤ d) (hn : 2 ≤ n) (len : slots.length = n-1) :
    Pattern (splitBudget d a b) h slots ↔
      if numAxes slots = 1 then h ≤ b else
        h ≤ a+b ∨ (d < n ∧ d-1 ≤ numAxes slots ∧ (h-a)*(d-1) ≤ a) := by
  rw [splitPattern hd hn len]
  exact _root_.Profile.directions hd
    (axesCount_pos (fun e => by simp [e] at len; omega)) (Nat.le_trans (axesCount_le slots) (by omega))


/-- The complement of a singleton is exactly the support of a word
with a single distinguished label. -/
theorem budgetSolo {X : Type} (hd : 3 ≤ d) (c : X) (y : Fin d → X) :
    splitBudget d a b (fun i => y i ≠ c) = if Solo c y then a else b := by
  by_cases one : Solo c y
  · rw [if_pos one]
    obtain ⟨i,yi,rest⟩ := one
    have eq : (fun j => y j ≠ c) = (· ≠ i) := by
      funext j
      exact propext ⟨fun e ji => e (ji ▸ yi),rest j⟩
    rw [eq]
    change Layer.one (countBudget d _) i = a
    rw [countBudget_one,if_pos rfl]
  rw [if_neg one]
  by_cases star : ∃ i, y i = c
  · obtain ⟨i,yi⟩ := star
    obtain ⟨j,missing⟩ := Classical.not_forall.mp
      (show ¬ ∀ j, j ≠ i → y j ≠ c from fun f => one ⟨i,yi,f⟩)
    have ji : j ≠ i := fun eq => missing (fun d => False.elim (d eq))
    have yj : y j = c := Classical.byContradiction (fun ne => missing (fun _ => ne))
    let U := (indices d).filter (fun k => decide (y k ≠ c))
    have mem (x) : x ∈ U ↔ y x ≠ c := by simp [U,indices_mem]
    have nu : U.Nodup := List.Pairwise.filter _ (indices_nd d)
    have nd : (i::j::U).Nodup := by simp [mem,nu,yi,yj,ji.symm]
    have bound := graphLength nd
    simp only [List.length_cons] at bound
    rw [splitBudget,countBudget_eq _ nu _ (fun x => (mem x).symm),if_neg (by omega)]
  · have all (i) : y i ≠ c := fun yi => star ⟨i,yi⟩
    rw [splitBudget,countBudget_eq _ (indices_nd d) _
      (fun i => ⟨fun _ => indices_mem i,fun _ => all i⟩),indices_len,if_neg (by omega)]

variable {X K : Type} [Add K] [Mul K] [OfNat K 0] [OfNat K 1]
variable {z : Int → K} {m : Int} {c : X} {Z G : Tensor (Fin d) X K}

theorem splitValid (hd : 3 ≤ d) :
    Valid z m (splitBudget d a b) h c Z G ↔ SplitAdmissible z m a b h c Z G := by
  constructor
  · rintro ⟨grid,rest⟩
    refine ⟨?_,?_,rest⟩
    · intro y solo
      have g := grid y
      rwa [budgetSolo hd,if_pos solo] at g
    · intro y multi
      have g := grid y
      rwa [budgetSolo hd,if_neg multi] at g
  · rintro ⟨x,y,rest⟩
    refine ⟨?_,rest⟩
    intro w
    rw [budgetSolo hd]
    split
    · exact x w (by assumption)
    · exact y w (by assumption)


/-- A previously used direction can receive one extra label. When all
labels were used up, the old assignment still covers the base cost. -/
theorem Pattern.repeatAxis {i : Fin d} (p : Pattern B h slots) (hi : i ∈ slots) :
    Pattern B h (i :: slots) := by
  rcases p with ⟨x,hx,same,cost⟩|⟨mix,S,nd,ne,miss,sub,fit⟩
  · refine .inl ⟨x,List.mem_cons_of_mem _ hx,?_,cost⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|mem
    · exact same _ hi
    · exact same _ mem
  obtain ⟨x,hx,y,hy,diff⟩ := mix
  refine .inr ⟨⟨x,List.mem_cons_of_mem _ hx,y,List.mem_cons_of_mem _ hy,diff⟩,
    S,nd,ne,miss,fun j hj => List.mem_cons_of_mem _ (sub j hj),.inl ?_⟩
  rw [List.length_cons]
  rcases fit with ⟨lt,base⟩|⟨full,t,cap,cov⟩
  · exact ⟨by omega,base⟩
  · exact ⟨by omega,Nat.le_trans (graphMonoTotal (fun j hj => (cov j hj).1)) cap⟩

theorem extendPattern (existsList : ∃ L : List (Fin d), L.length = N ∧ Pattern B h L) :
    ∃ L : List (Fin d), L.length = N+1 ∧ Pattern B h L := by
  obtain ⟨L,len,p⟩ := existsList
  have non : L ≠ [] := by
    rintro rfl
    simp [Pattern] at p
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ non
  exact ⟨i :: L,by rw [List.length_cons,len],p.repeatAxis hi⟩

theorem threshold_mono (hd : 3 ≤ d) (hn : 2 ≤ n) (b : Nat → Nat) :
    _root_.Profile.threshold d n b ≤ _root_.Profile.threshold d (n+1) b := by
  rw [← count_iff hd (show 2 ≤ n+1 by omega)]
  rw [show n+1-1 = n-1+1 by omega]
  exact extendPattern ((count_iff hd hn).mpr (Nat.le_refl _))

def Possible (B : Budget (Fin d)) (h n : Nat) :=
  if n = 2 then ∃ i, h ≤ B (· = i) else FreeChoice B h (n-1)

theorem possible_iff (hd : 3 ≤ d) (hn : 2 ≤ n) :
    (∃ slots : List (Fin d), slots.length = n-1 ∧ Pattern B h slots) ↔ Possible B h n := by
  unfold Possible
  split
  · rw [show n-1 = 1 by omega]
    exact oneLabel B h
  · exact unrestricted hd (by omega)

theorem possible_mono (hd : 3 ≤ d) (hn : 2 ≤ n) (p : Possible B h n) :
    Possible B h (n+1) := by
  rw [← possible_iff hd (by omega),show n+1-1 = n-1+1 by omega]
  exact extendPattern ((possible_iff hd hn).mpr p)

/-- After d+1 labels the saturation test disappears for every budget. -/
theorem possible_stable (hd : 3 ≤ d) (hn : d < n) :
    Possible B h n ↔
      ∃ S : List (Fin d), S.Nodup ∧ S ≠ [] ∧ S.length < d ∧ total (delta B h) S ≤ B (· ∈ S) := by
  rw [Possible,if_neg (show n ≠ 2 by omega)]
  constructor
  · rintro ⟨S,nd,ne,lt,_,fit⟩
    refine ⟨S,nd,ne,lt,?_⟩
    rcases fit with ⟨_,base⟩|⟨full,_⟩
    · exact base
    · omega
  · rintro ⟨S,nd,ne,lt,base⟩
    exact ⟨S,nd,ne,lt,by omega,.inl ⟨by omega,base⟩⟩

end Layer
