import AxisAdapter
import PureContract
/-! Necessity for a prescribed list, with a different single-star budget on
each axis. Signed divisibility levels suffice, including at ramified primes. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical

variable {d n h : Nat} {a : Fin d → Nat} {slots S : List (Fin d)}

def axisMax (a : Fin d → Nat) (S : List (Fin d)) :=
  S.foldr (fun i b => max (a i) b) 0

theorem axisMax_le {u : Nat} : axisMax a S ≤ u ↔ ∀ i ∈ S, a i ≤ u := by
  induction S with
  | nil => simp [axisMax]
  | cons i S ih =>
    change max (a i) (axisMax a S) ≤ u ↔ _
    simp only [Nat.max_le,ih,List.forall_mem_cons]

theorem axisMax_mem (a : Fin d → Nat) (ne : S ≠ []) :
    ∃ i ∈ S, a i = axisMax a S := by
  apply Classical.byContradiction
  intro no
  have strict i (hi : i ∈ S) := Nat.lt_of_le_of_ne
    (axisMax_le.mp (Nat.le_refl (axisMax a S)) i hi) (fun eq => no ⟨i,hi,eq⟩)
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ne
  have := strict i hi
  have dec : axisMax a S ≤ axisMax a S - 1 := axisMax_le.mpr
    (fun j hj => Nat.le_sub_one_of_lt (strict j hj))
  omega

variable {K X : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {s : Scale K} {c : X} {T : Tensor (Fin d) X K}
variable {l : List X} {bs : List (Piece (Fin d) X K)}
variable {B : Bench s (axisBudget a) h c T bs l (indices d)}
variable {y : Fin d → X}
variable (p : Pick B S y)
variable (off : ∀ v, ∀ i j, v i ≠ v j → ¬ Solo c v → Level s h (T v))

include p in
private theorem rawAt (i : Fin d) (hi : i ∈ S) :
    Level s ((h:Int)-a i) (B.S i (y i)) := by
  have low := B.raw i _ ((p.ord i).mp hi)
  rwa [axisOne] at low

omit [Laws K] in
/-- If the all-star word has too few ordinary axes to be a one-star entry,
then the product must consume the entire precision h. -/
theorem soloFew {v : Fin d → X} {U : List (Fin d)} {ps : List (Piece (Fin d) X K)}
    {V : Tensor (Fin d) X K} {b : Budget (Fin d)} {D : Bench s b h c V ps l (indices d)}
    (p : Pick D U v) (few : U.length < d-1)
    (off : ∀ v, ∀ i j, v i ≠ v j → ¬ Solo c v → Level s h (V v)) :
    Level s h (V v) := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ p.non
  obtain ⟨j,hj⟩ := (properLength p.nd).mpr (by omega)
  have eq : v j = c := Classical.byContradiction fun n => hj ((p.ord j).mpr n)
  have diff : v i ≠ v j := by rw [eq]; exact (p.ord i).mp hi
  have ns : ¬ Solo c v := by
    rintro ⟨r,_,away⟩
    have nd := indices_nd d
    have bound := Strip.count (ys:=U) (nd.erase r) (fun k hk =>
      (p.ord k).mpr (away k (nd.mem_erase_iff.mp hk).1))
    rw [List.length_erase_of_mem (indices_mem _),indices_len] at bound
    omega
  exact off v i j diff ns

include p in
omit [Laws K] in
private theorem loneStar {w : Fin d} (miss : w ∉ S) (size : S.length + 1 = d) :
    Level s (-(a w:Int)) (T y) := by
  have yw : y w = c := Classical.byContradiction fun no => miss ((p.ord w).mpr no)
  have rest (i) (iw : i ≠ w) : y i ≠ c := by
    apply (p.ord i).mp
    have all := listFull (w::S) (indices d) (List.nodup_cons.mpr ⟨miss,p.nd⟩)
      (by rw [indices_len,List.length_cons]; omega) (fun k _ => indices_mem k) i (indices_mem i)
    exact (List.mem_cons.mp all).resolve_left iw
  have grid := B.gridOne y w yw rest
  rwa [axisOne] at grid

include p off in
/-- The heavy pivot pays full precision at either of its two coordinates.
Testing any other axis i then costs min(h,a_i) extra, without rounding. -/
theorem axisCornerCost (full : l.length ≤ S.length) {w : Fin d} (miss : w ∉ S)
    (size : S.length + 1 = d) {j : Fin d} (hj : j ∈ S) (high : Level s h (B.S j (y j)))
    {i : Fin d} (hi : i ∈ S.erase j) :
    S.length * h + min h (a i) ≤ total a (S.erase j) + a w := by
  obtain ⟨ij,si⟩ := p.nd.mem_erase_iff.mp hi
  let t := fun k => if k = j then 0 else if k = i then max h (a i) else a k
  have ti : t i = max h (a i) := by simp [t,ij]
  have low (k) (hk : k ∈ S) : Level s ((h:Int)-t k) (B.S k (y k)) := by
    by_cases kj : k = j
    · subst k; simpa [t] using high
    apply (rawAt p k hk).down
    by_cases ki : k = i
    · subst k; rw [ti]; omega
    simp [t,kj,ki]
  have bound := B.weightedContract p (p.only full) ⟨w,miss⟩ off si t
    (by rw [ti]; omega) low
  have eq := graphEqTotal t a (S:=(S.erase j).erase i) (by
    intro k hk
    obtain ⟨ki,mem⟩ := (p.nd.erase j).mem_erase_iff.mp hk
    have kj := (p.nd.mem_erase_iff.mp mem).1
    simp [t,kj,ki])
  have cost : total t S + min h (a i) = h + total a (S.erase j) := by
    rw [graphRemove t p.nd hj,graphRemove t (p.nd.erase j) hi,eq,
      graphRemove a (p.nd.erase j) hi,ti,show t j = 0 by simp [t]]
    omega
  apply Nat.le_of_not_lt
  intro fail
  exact p.small (((loneStar p miss size).mul bound).down (by omega))

/- Every allowed single-star word on three labels uses all three.
The full-alphabet inverse bound then applies at every small pivot. -/
include p off in
private theorem orderThree (slots : List (Fin d)) (sub : ∀ i ∈ S, i ∈ slots)
    (full : l.length ≤ S.length) (len : S.length = slots.length)
    {w : Fin d} (miss : w ∉ S) (size : S.length + 1 = d) (three : d = 3) :
    AxisSpare a h slots ∨ S.length * h ≤ a w := by
  by_cases cheap : ∃ i ∈ S, 2*h ≤ a i
  · obtain ⟨i,hi,ok⟩ := cheap
    left
    exact ⟨[i],by simp,by simp,by simpa using sub i hi,by simp; omega,
      .inl ⟨by simp; omega,by simpa [total] using ok⟩⟩
  have alpha (v : Fin d → X) (i j) (diff : v i ≠ v j) (miss : ¬ ∀ x, ∃ k, v k = x) :
      Level s h (T v) := by
    by_cases solo : Solo c v
    · obtain ⟨r,hr,away⟩ := solo
      apply B.off v i j diff
      intro valid
      obtain ⟨x,hx⟩ := Classical.not_forall.mp miss
      obtain ⟨k,kr,_⟩ := B.sh.axes r r
      have lists := listFull [x,v k] l (by simp [show x ≠ v k from fun e => hx ⟨k,e.symm⟩])
        (by simp; omega) (by
          intro t ht
          simp at ht
          rcases ht with rfl | rfl
          · exact B.mem (fun e => hx ⟨r,hr.trans e.symm⟩)
          exact B.mem (away k kr))
      apply valid.2 r hr (v k) (away k kr)
      exact fun u ur => List.mem_singleton.mp ((List.mem_cons.mp
        (lists _ (B.mem (away u ur)))).resolve_left (fun e => hx ⟨u,e⟩))
    exact off v i j diff solo
  have all (k) (hk : k ∈ S) : Level s h (B.S k (y k)) := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨t,pt,other,low,only⟩ := B.alphabetLow alpha (p.piv k hk).1 bad
    obtain ⟨u,eq,high⟩ := B.alphabetFlip alpha pt other low only
    rw [p.only full k t pt] at eq
    have one := high.mul (rawAt p k hk)
    rw [eq] at one
    exact cheap ⟨k,hk,Nat.le_of_not_lt (fun lt => one.proper (by omega))⟩
  have bound := powBound s h (fun k => B.S k (y k)) S all
  right
  apply Nat.le_of_not_lt
  intro fail
  exact p.small (((loneStar p miss size).mul bound).down (by omega))

/- Fewer than d-1 occupied positions produce a multiple of the precision
on the all-star row. If no label was spare, remove the heavy pivot. -/
include p off in
private theorem shortSet (size : l.length = slots.length) (many : 2 ≤ slots.length)
    (sub : ∀ i ∈ S, i ∈ slots) (few : S.length + 2 ≤ d) :
    AxisSpare a h slots := by
  have big := soloFew p (by omega) off
  by_cases free : S.length < slots.length
  · refine ⟨S,p.nd,p.non,sub,free,.inl ⟨few,?_⟩⟩
    have bound := signedBound s h a (fun i => B.S i (y i)) S (rawAt p)
    rw [Nat.add_mul,Nat.one_mul]
    apply Nat.le_of_not_lt
    intro fail
    exact p.small ((big.mul bound).down (by omega))
  have eq : l.length = S.length := by have := p.bound; omega
  obtain ⟨j,hj,high⟩ := B.clean p (p.only (by omega)) ((properLength p.nd).mpr (by omega)) off
  letI : DecidableEq (Fin d) := fun _ _ => Classical.propDecidable _
  have len := List.length_erase_of_mem hj
  have ne : S.erase j ≠ [] := by
    intro no
    rw [no,List.length_nil] at len
    omega
  refine ⟨S.erase j,p.nd.erase _,ne,
    fun k hk => sub k (List.mem_of_mem_erase hk),by omega,.inl ⟨by omega,?_⟩⟩
  have bound := signedBound s h a (fun i => B.S i (y i)) (S.erase j)
    (fun i hi => rawAt p i (List.mem_of_mem_erase hi))
  rw [Nat.add_mul,Nat.one_mul]
  apply Nat.le_of_not_lt
  intro fail
  apply p.small
  rw [splitErase p.nd hj]
  exact (big.mul (high.mul bound)).down (by omega)

/- When all d axes occur the selected entry is an ordinary non-diagonal
entry. Dropping any axis gives the d-1 direction alternative. -/
include p in
private theorem allAxes (hd : 3 ≤ d) (size : l.length = slots.length)
    (sub : ∀ i ∈ S, i ∈ slots) (eq : S.length = d) : AxisSpare a h slots := by
  obtain ⟨i,hi,j,hj,ij⟩ := graphSlotsPair p.nd (by omega)
  have ne : y i ≠ y j := fun e => ij (B.unique (p.piv _ hi) (e.symm ▸ p.piv _ hj))
  have big := B.off y i j ne (by
    rintro ⟨⟨k,hk⟩,_⟩
    have all := listFull S (indices d) p.nd (by rw [indices_len,eq]; omega) (fun r _ => indices_mem r)
    exact ((p.ord k).mp (all k (indices_mem k))) hk)
  have len := List.length_erase_of_mem hi
  have non : S.erase i ≠ [] := by
    intro no
    rw [no,List.length_nil] at len
    omega
  refine ⟨S.erase i,p.nd.erase _,non,fun k hk => sub k (List.mem_of_mem_erase hk),
    by have := p.bound; omega,.inr ⟨by omega,i,p.nd.not_mem_erase,?_⟩⟩
  have bound := signedBound s h a (fun k => B.S k (y k)) S (rawAt p)
  rw [← Int.ofNat_mul,graphRemove a p.nd hi] at bound
  have le := Nat.mul_le_mul_right h (show (S.erase i).length ≤ S.length by omega)
  apply Nat.le_of_not_lt
  intro fail
  exact p.small ((big.mul bound).down (by omega))

include p in
private theorem oneMissing (sub : ∀ i ∈ S, i ∈ slots) (le : S.length < slots.length)
    (size : S.length + 1 = d) {w : Fin d} (miss : w ∉ S) : AxisSpare a h slots := by
  refine ⟨S,p.nd,p.non,sub,le,.inr ⟨size,w,miss,?_⟩⟩
  have bound := signedBound s h a (fun i => B.S i (y i)) S (rawAt p)
  apply Nat.le_of_not_lt
  intro fail
  exact p.small (((loneStar p miss size).mul bound).down (by omega))

include p off in
/-- For d ≥ 4 choose a largest remaining budget. At order three,
the stronger two-row bound replaces this choice. -/
theorem axisFullCorner (hd : 3 ≤ d) (sub : ∀ i ∈ S, i ∈ slots)
    (len : S.length = slots.length) (full : l.length ≤ S.length)
    (size : S.length + 1 = d) {w : Fin d} (miss : w ∉ S) :
    AxisSpare a h slots ∨ AxisCorner a h slots := by
  have nd := axisFullNodup p.nd len sub
  have rev := listFull S slots p.nd (by omega) sub
  have out : w ∉ slots := fun hw => miss (rev w hw)
  by_cases three : d = 3
  · rcases orderThree p off slots sub full len miss size three with e|e
    · exact .inl e
    exact .inr ⟨nd,by omega,w,out,.inl (by rw [← len]; exact e)⟩
  obtain ⟨j,hj,high⟩ := B.clean p (p.only full) ⟨w,miss⟩ off
  have ne : S.erase j ≠ [] := by
    intro no
    have eq := List.length_erase_of_mem hj
    rw [no,List.length_nil] at eq
    omega
  obtain ⟨i,hi,top⟩ := axisMax_mem a ne
  have bound := axisCornerCost p off full miss size hj high hi
  have perm := Tabulate.permExt S slots p.nd nd (fun k => ⟨sub k,rev k⟩)
  refine .inr ⟨nd,by omega,w,out,.inr ⟨by omega,j,sub j hj,S.erase j,
    .trans (Tabulate.permErase j S hj) perm,min h (a i),Nat.min_le_left _ _,?_,?_⟩⟩
  · by_cases le : h ≤ a i
    · exact .inl (by omega)
    exact .inr (axisMax_le.mp (by omega))
  rw [← len]; exact bound

include p off in
/-- Extract the budget and the spare-label or saturated alternative
from a selected input of the all-star contraction. -/
theorem axisWord (hd : 3 ≤ d) (size : l.length = slots.length)
    (many : 2 ≤ slots.length) (sub : ∀ i ∈ S, i ∈ slots) :
    AxisSpare a h slots ∨ AxisCorner a h slots := by
  have upper := graphLength p.nd
  by_cases whole : S.length = d
  · exact .inl (allAxes p hd size sub whole)
  by_cases few : S.length + 2 ≤ d
  · exact .inl (shortSet p off size many sub few)
  obtain ⟨w,miss⟩ := (properLength p.nd).mpr (by omega)
  by_cases spare : S.length < slots.length
  · exact .inl (oneMissing p sub spare (by omega) miss)
  have len := p.bound
  exact axisFullCorner p off hd sub (by omega) (by omega) (by omega) miss

variable {z : Int → K} {m : Int} {c : Fin n} {Z G : Tensor (Fin d) (Fin n) K}

/-- A prescribed pure single-star decomposition forces either a spare-label
budget or a full list using all but one axis. -/
theorem axisNecessary (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : 2 ≤ n) (len : slots.length = n-1)
    (ok : AxisSupport z m a h c Z G) (real : Realizes slots Z) :
    AxisPattern a h slots := by
  clear hn
  have valid := axisValid hz hd ok
  have pair : ∃ i ∈ slots, ∃ j ∈ slots, i ≠ j := by
    rcases (patternOf hz hm hh hd valid real (by omega)).2 with ⟨i,_,_,cost⟩|⟨dif,_⟩
    · rw [axisSingleton hd] at cost; omega
    exact dif
  refine ⟨pair,?_⟩
  have many := Nat.le_trans (axesPair.mpr pair) (axesCount_le (slots:=slots))
  obtain ⟨ps,rfl,rep⟩ := real
  have count : ps.length ≤ n-1 := by rw [List.length_map] at len; omega
  obtain ⟨_,r,rfl,rfl,xs,lx,⟨D⟩⟩ := setup hz hm hh hd valid rep count
  have pure (y : Fin d → Fin n) (i j) (ne : y i ≠ y j) (no : ¬ Solo c y) :
      Level r h (Z y) := by
    have eq : Z y + G y = 0 := Classical.byContradiction fun nz => no (ok.2.2 y i j ne nz).2.1
    have err := (r.zero h).sub (r.multiply h (ok.1 y))
    rwa [← eq,addSub] at err
  obtain ⟨U,v,sel⟩ := D.pick
  exact axisWord sel pure hd (lx.trans len.symm) many (fun i hi => D.used (sel.piv i hi))

end Layer
