import RefinementTheorems

/- Statement audit. Work directly on M = Z + G, expose the two quantifiers
over tensors, and spell out the numerical branches at the call sites. -/
open Diagonal Bands Star Layer Strip
open scoped Classical
namespace ProfileAudit
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {a b h n d : Nat}
variable (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h) (hd : 3 ≤ d) (hn : 2 ≤ n)
variable (c : Fin n) (slots : List (Fin d))

def good (z : Int → K) (m : Int) (h : Nat) (B : (Fin d → Prop) → Nat)
    (c : Fin n) (Z G : Tensor (Fin d) (Fin n) K) : Prop :=
  (∀ y, ∃ k : Int, G y = z (m^h*k)) ∧
  (∀ x, Z (fun _ => x) + G (fun _ => x) = 1) ∧
  ∀ y, ∀ i j, y i ≠ y j → Z y + G y ≠ 0 →
    ((∃ i, y i = c) ∧ (∀ i, y i = c → ∀ t, t ≠ c → ¬ (∀ j, j ≠ i → y j = t))) ∧
    ∃ k : Int, z (m ^ B (fun i => y i ≠ c)) * (Z y + G y) = z k

def ordered (slots : List (Fin d)) (Z : Tensor (Fin d) (Fin n) K) : Prop :=
  ∃ ps : List (Piece (Fin d) (Fin n) K), ps.map Piece.axis = slots ∧
    ∀ x, Z x = total (fun p : Piece (Fin d) (Fin n) K => p.first (x p.axis) * p.rest x) ps

include hz hm hh hd hn

example (B : (Fin d → Prop) → Nat) (len : slots.length = n-1) :
    let δ := fun i => h - B (fun j => j ≠ i)
    (∃ Z G, good z m h B c Z G ∧ ordered slots Z ∧ Minimum (n-1) Z) ↔
    (∃ i ∈ slots, (∀ j ∈ slots, j = i) ∧ h ≤ B (· = i)) ∨
    ((∃ i ∈ slots, ∃ j ∈ slots, i ≠ j) ∧ ∃ S : List (Fin d), S.Nodup ∧ S ≠ [] ∧
      (∃ i, i ∉ S) ∧ (∀ i ∈ S, i ∈ slots) ∧
      ((S.length < n-1 ∧ total δ S ≤ B (· ∈ S)) ∨
       (S.length = n-1 ∧ ∃ t : Fin d → Nat, total t S ≤ B (· ∈ S) ∧
        ∀ i ∈ S, δ i ≤ t i ∧ ∃ j ∈ S, i ≠ j ∧ h ≤ t i + t j + B (fun k => k ≠ i ∧ k ≠ j)))) := by
  have eq := directionClassification hz hm hh hd hn B c len
  unfold Pattern Fits at eq
  rw [len] at eq
  exact eq

example (a b : Nat) (len : slots.length = n-1) :
    let r := ((indices d).filter (fun i => decide (i ∈ slots))).length
    (∃ Z G : Tensor (Fin d) (Fin n) K, SplitOnSupport z m a b h c Z G ∧
      ordered slots Z ∧ Minimum (n-1) Z) ↔
    if r = 1 then h ≤ b else
      h ≤ a+b ∨ (d < n ∧ d-1 ≤ r ∧ (h-a)*(d-1) ≤ a) :=
  sharpDirections hz hm hh hd hn a b c len

example (B : Budget (Fin d)) {r : Nat} (pos : 1 ≤ r) (le : r ≤ d) (enough : r ≤ n-1) :
    (∃ L : List (Fin d), L.length = n-1 ∧ numAxes L = r ∧
      ∃ Z G, good z m h B c Z G ∧ ordered L Z ∧ Minimum (n-1) Z) ↔
    if r = 1 then ∃ i, h ≤ B (· = i)
    else ∃ S : List (Fin d), S.Nodup ∧ S ≠ [] ∧ S.length < d ∧ S.length ≤ r ∧ Fits B h (n-1) S :=
  exactDirections hz hm hh hd hn B c pos le enough

example (B : Budget (Fin d)) :
    let pass := if n = 2 then ∃ i, h ≤ B (· = i) else
      ∃ S : List (Fin d), S.Nodup ∧ S ≠ [] ∧ S.length < d ∧
        (S.length = n-1 → S.length ≤ d-2) ∧ Fits B h (n-1) S
    let r := if pass then n-1 else n
    (∀ Z G, good z m h B c Z G → ∀ k, Uses k Z → r ≤ k) ∧
    ∃ Z G, good z m h B c Z G ∧ Uses r Z ∧ ∀ k, Uses k Z → r ≤ k := by
  have p := profileMinimum hz hm hh hd hn B c
  simp only [Opt, Possible, FreeChoice, Minimum] at p
  dsimp only
  split <;> split at p <;> first | exact p | contradiction

example (b : Nat → Nat) :
    let B := fun P : Fin d → Prop => b ((indices d).filter (fun i => decide (P i))).length
    let N := n-1
    let a := b (d-1)
    let R := Profile.free b (min (N-1) (d-1))
    let τ := if n = 2 then b 1 else
      a + max R (if N ≤ d-2 then min (b N / N) ((b N + b (d-2) - a)/(N-1)) else 0)
    let r := if h ≤ τ then n-1 else n
    (∀ Z G, good z m h B c Z G → ∀ k, Uses k Z → r ≤ k) ∧
    ∃ Z G, good z m h B c Z G ∧ Uses r Z ∧ ∀ k, Uses k Z → r ≤ k :=
  stratifiedMinimum hz hm hh hd hn b c

example (a : Nat) :
    let admissible := fun Z G : Tensor (Fin d) (Fin n) K =>
      (∀ y, ∃ k : Int, G y = z (m^h*k)) ∧
      (∀ x, Z (fun _ => x) + G (fun _ => x) = 1) ∧
      ∀ y, ∀ i j, y i ≠ y j → Z y + G y ≠ 0 →
        (∃ i, y i = c ∧ ∀ j, j ≠ i → y j ≠ c) ∧
        ((∃ i, y i = c) ∧ (∀ i, y i = c → ∀ t, t ≠ c → ¬ (∀ j, j ≠ i → y j = t))) ∧
        ∃ k : Int, z (m^a) * (Z y + G y) = z k
    let σ := if d < n then a + a/(d-1) else
      if n = d ∧ 4 ≤ d then (d-1)*a/d else (n-2)*a/(n-1)
    let r := if h ≤ σ then n-1 else n
    (∀ Z G, admissible Z G → ∀ k, Uses k Z → r ≤ k) ∧
    ∃ Z G, admissible Z G ∧ Uses r Z ∧ ∀ k, Uses k Z → r ≤ k :=
  pureOnSupport hz hm hh hd hn a c

omit hn in
example (B : Budget (Fin d)) (large : d < n) :
    let cost := fun i => h - B (fun j => j ≠ i)
    let pass := ∃ S : List (Fin d), S.Nodup ∧ S ≠ [] ∧ S.length < d ∧ total cost S ≤ B (· ∈ S)
    let r := if pass then n-1 else n
    (∀ Z G, good z m h B c Z G → ∀ k, Uses k Z → r ≤ k) ∧
    ∃ Z G, good z m h B c Z G ∧ Minimum r Z := by
  have w := stableMinimum hz hm hh hd large B c
  dsimp only [Opt, delta, one] at w
  dsimp only
  split <;> split at w <;> first | exact w | contradiction

omit hh in
example (le : n ≤ d) (c' : Fin (n+1)) :
    let b := fun j => if j = d-1 then 2*j*j else j*j
    let H := Profile.threshold d n b + 1
    Opt z m (countBudget d b) H c n ∧ Opt z m (countBudget d b) H c' n :=
  jumpWitness hz hm hd hn le c c'
end ProfileAudit

/- Small regressions for regimes which cannot be identified with one another. -/
example : Profile.sigma 3 3 12 = 6 ∧ Profile.sigma 4 4 12 = 9 ∧
    Profile.sigma 4 2 12 = 0 ∧ Profile.sigma 4 3 12 = 6 ∧ Profile.sigma 4 5 12 = 16 := by decide

example : Profile.threshold 4 3 (fun j => if j = 2 then 2 else 0) = 1 ∧
    Profile.threshold 4 4 (fun j => if j = 2 then 2 else 0) = 1 := by decide

example : [2,3,4,5,6,7].map (fun n => Profile.threshold 5 n (Profile.jumps 5)) =
    [1,33,34,35,40,40] := by decide

example {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
    {z : Int → K} (hz : IntegerMap z) {m : Int} (hm : 2 ≤ m) (c : Fin 4) :
    let ok := fun L : List (Fin 3) =>
      ∃ Z G : Tensor (Fin 3) (Fin 4) K, SplitOnSupport z m 4 0 6 c Z G ∧
        Realizes L Z ∧ Minimum 3 Z
    ok [0,0,1] ∧ ok [0,1,2] ∧ ¬ ok [0,0,0] := by
  have eq := fun (L : List (Fin 3)) (len : L.length = 4-1) =>
    sharpDirections hz hm (show 1 ≤ 6 by decide) (show 3 ≤ 3 by decide)
      (show 2 ≤ 4 by decide) 4 0 c len
  dsimp only
  rw [eq [0,0,1] rfl,eq [0,1,2] rfl,eq [0,0,0] rfl]
  decide

/- Setting the multi-star exponent to zero still permits nonzero integers.
In this example removing those entries increases the minimum by one. -/
example {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
    {z : Int → K} (hz : IntegerMap z) {m : Int} (hm : 2 ≤ m) (c : Fin 3) :
    (∃ Z G : Tensor (Fin 3) (Fin 3) K, SplitOnSupport z m 2 0 2 c Z G ∧ Minimum 2 Z) ∧
    (∀ Z G : Tensor (Fin 3) (Fin 3) K, Pure z m 2 2 c Z G → ∀ k, Uses k Z → 3 ≤ k) := by
  have hd : 3 ≤ 3 := Nat.le_refl _
  have hn : 2 ≤ 3 := by decide
  have hh : 1 ≤ 2 := by decide
  obtain ⟨Z,G,ok,_,opt⟩ := (sharpDirections hz hm hh hd hn 2 0 c (slots:=[0,1]) rfl).mpr
    (by decide)
  exact ⟨⟨Z,G,ok,opt⟩,(pureOnSupport hz hm hh hd hn 2 c).1⟩

open ProfileAudit

/- Recover the two distinct quantifiers in the fixed-tensor
counterexamples without using the predicates for the matrix sections. -/
example {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
    {z : Int → K} (hz : IntegerMap z) {m : Int} (hm : 2 ≤ m) :
    let B := fun P : Fin 3 → Prop =>
      if ((indices 3).filter (fun i => decide (P i))).length = 2 then 4 else 0
    ∃ Z G Z' G' : Tensor (Fin 3) (Fin 4) K,
      good z m 6 B 3 Z G ∧ ordered [0,0,1] Z ∧ Minimum 3 Z ∧
      ¬ ordered [0,1,1] Z ∧ Z' ≠ Z ∧
      good z m 6 B 3 Z' G' ∧ ordered [0,1,1] Z' ∧ Minimum 3 Z' := by
  obtain ⟨Z,G,_,ok,r,opt,_,_,no,T,H,ne,ok',r',opt'⟩ := fixedThree hz hm
  exact ⟨Z,G,T,H,ok,r,opt,no _ (Tabulate.permRefl _),ne,ok',r',opt'⟩

example {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
    {z : Int → K} (hz : IntegerMap z) {m : Int} (hm : 2 ≤ m)
    {h : Nat} (hh : 1 ≤ h) (B : (Fin 4 → Prop) → Nat) (room : h ≤ B (· = 0)) :
    ∃ Z G Z' G' : Tensor (Fin 4) (Fin 4) K,
      good z m h B 3 Z G ∧ good z m h B 3 Z' G' ∧
      (∀ w, Z w + G w = Z' w + G' w) ∧ Z' ≠ Z ∧
      ordered [0,0,1] Z ∧ Minimum 3 Z ∧ ¬ ordered [0,1,1] Z ∧
      ordered [0,1,1] Z' ∧ Minimum 3 Z' := by
  obtain ⟨Z,G,T,H,ok,ok',same,ne,r,opt,no,s,best⟩ := fixedFourSameM hz hm hh room
  exact ⟨Z,G,T,H,ok,ok',same,ne,r,opt,no _ (Tabulate.permRefl _),s,best⟩

/- Maximal support. On the original support there is one precision
bound independent of n. After restoring any one lone-star word, an
integral tensor of rank n-1 works at all precisions with zero error. -/
example {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
    {z : Int → K} (hz : IntegerMap z) {m : Int} (hm : 2 ≤ m)
    {d : Nat} (hd : 3 ≤ d) (B : (Fin d → Prop) → Nat) :
    ∃ R : Nat, ∀ n : Nat, 2 ≤ n → ∀ c : Fin n, ∀ h : Nat, 2*R < h →
      ∀ Z G, good z m h B c Z G → Minimum n Z := by
  obtain ⟨R,cap⟩ := budgetBound B
  exact ⟨R,fun _ hn _ _ high _ _ ok => fullAbove hz hm hd hn cap high ok⟩

example {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
    {z : Int → K} (hz : IntegerMap z) {d n : Nat} (hd : 3 ≤ d)
    (i : Fin d) (c t : Fin n) (tc : t ≠ c) :
    ∃ Z : Tensor (Fin d) (Fin n) K,
      ordered (List.replicate (n-1) i) Z ∧ Minimum (n-1) Z ∧
      (∀ y, Z y = if (∀ j, y j = y i) ∨
        (y i = c ∧ ∀ j, j ≠ i → y j = t) ∨ (y i = t ∧ ∀ j, j ≠ i → y j = c)
        then 1 else 0) ∧
      ∀ (m : Int) (h : Nat) (B : (Fin d → Prop) → Nat),
        (∀ _ : Fin d → Fin n, ∃ r : Int, (0 : K) = z (m^h*r)) ∧
        (∀ x, Z (fun _ => x) + 0 = 1) ∧
        ∀ y, ∀ j k, y j ≠ y k → Z y + 0 ≠ 0 →
          (Allowed c y ∨ (y i = c ∧ ∀ j, j ≠ i → y j = t)) ∧
          ∃ a : Int, z (m ^ B (fun j => y j ≠ c)) * (Z y + 0) = z a :=
  maximalSupport hz hd i tc

/- Unequal caps. State the model on words, including the two distinct
ordinary labels. Spell out every numerical test independently of the
auxiliary witnesses in the construction. -/
namespace AxisAudit
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h n d : Nat}
variable (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h) (hd : 3 ≤ d) (hn : 2 ≤ n)
variable (c : Fin n) (slots : List (Fin d)) (a : Fin d → Nat)

def words (z : Int → K) (m : Int) (a : Fin d → Nat) (h : Nat) (c : Fin n)
    (Z G : Tensor (Fin d) (Fin n) K) : Prop :=
  (∀ y, ∃ k : Int, G y = z (m^h*k)) ∧
  (∀ x, Z (fun _ => x) + G (fun _ => x) = 1) ∧
  ∀ y, ∀ i j, y i ≠ y j → Z y + G y ≠ 0 →
    ∃ k, y k = c ∧ (∀ l, l ≠ k → y l ≠ c) ∧
      (∃ u v, u ≠ k ∧ v ≠ k ∧ y u ≠ y v) ∧
      ∃ p : Int, z (m ^ a k) * (Z y + G y) = z p

include hd in
omit [Sub K] [Laws K] in
theorem literal {a : Fin d → Nat} {c : Fin n} {Z G : Tensor (Fin d) (Fin n) K} :
    words z m a h c Z G ↔ AxisSupport z m a h c Z G :=
  (axisSupport_words hd).symm

include hz hm hh hd hn in
example (len : slots.length = n-1) :
    let r := ((indices d).filter (fun i => decide (i ∈ slots))).length
    let b := fun j => (slots.erase j).foldr (fun i t => max (a i) t) 0
    let A := total a (indices d)
    (∃ Z G, words z m a h c Z G ∧ ordered slots Z ∧ Minimum (n-1) Z) ↔
    2 ≤ r ∧
      ((∃ S : List (Fin d), S.Nodup ∧ S ≠ [] ∧ (∀ i ∈ S, i ∈ slots) ∧
         S.length < n-1 ∧ S.length ≤ d-2 ∧ (S.length+1)*h ≤ total a S) ∨
       (d < n ∧ d-1 ≤ r ∧ (d-1)*h ≤ A) ∨
       (n = d ∧ r = d-1 ∧ ∃ w, w ∉ slots ∧
         ((d-1)*h ≤ a w ∨ (4 ≤ d ∧ ∃ j ∈ slots, (d-1)*h + min h (b j) ≤ A - a j)))) := by
  simp only [literal (z:=z) hd]
  exact axisClassification hz hm hh hd hn a c len

include hz hm hh hd hn in
example (other : List (Fin d)) (len : slots.length = n-1) (len' : other.length = n-1)
    (same : ∀ i, i ∈ slots ↔ i ∈ other) :
    (∃ Z G, words z m a h c Z G ∧ ordered slots Z ∧ Minimum (n-1) Z) ↔
    (∃ Z G, words z m a h c Z G ∧ ordered other Z ∧ Minimum (n-1) Z) := by
  simp only [literal (z:=z) hd]
  exact axisRedistribute hz hm hh hd hn a c len len' same

/- Quantify over prefix lengths, avoiding any use of the recursive maximum
or the special-case definition of the prefix limit in the statement. -/
include hz hm hh hd hn in
example :
    let L := min (n-2) (d-2) + (if n = d ∧ 4 ≤ d then 1 else 0)
    let pass := (∃ s, s ≤ L ∧ h ≤ total a ((axisOrder a).take s) / (s+1)) ∨
      (d < n ∧ h ≤ total a (indices d) / (d-1))
    let r := if pass then n-1 else n
    (∀ Z G, words z m a h c Z G → ∀ k, Uses k Z → r ≤ k) ∧
    ∃ Z G, words z m a h c Z G ∧ Uses r Z ∧ ∀ k, Uses k Z → r ≤ k := by
  have lim : axisLimit d n = min (n-2) (d-2) + (if n = d ∧ 4 ≤ d then 1 else 0) := by
    unfold axisLimit; split <;> omega
  have peak := axisPeak_iff (a:=a) (h:=h) (k:=axisLimit d n)
  rw [lim] at peak
  have step (s : Nat) : (s+1)*h ≤ axisTopSum a s ↔ h ≤ total a ((axisOrder a).take s) / (s+1) := by
    rw [Nat.mul_comm,Nat.le_div_iff_mul_le (by omega)]
    exact Iff.rfl
  simp only [step] at peak
  have p := axisMinimum hz hm hh hd hn a c
  simp only [axisThreshold,axisTopSum_all,Minimum,lim] at p
  simp only [literal (z:=z) hd]
  have mx (x y : Nat) : h ≤ max x y ↔ h ≤ x ∨ h ≤ y := by omega
  by_cases big : d < n
  · simp only [big,if_true,mx,peak,true_and] at p ⊢
    exact p
  simp only [big,if_false,peak,false_and,or_false] at p ⊢
  exact p

include hd hn in
example (u : Nat) :
    axisThreshold n (fun _ : Fin d => u) =
      if d < n then u + u/(d-1) else
        if n = d ∧ 4 ≤ d then (d-1)*u/d else (n-2)*u/(n-1) :=
  axisThreshold_uniform hd hn u

include hz hm in
example (v : Nat) (c : Fin 4) :
    (∃ Z G, words z m (fun i : Fin 4 => if i = 3 then v else if i = 2 then 0 else 1) 5 c Z G ∧
      ordered [0,1,2] Z ∧ Minimum 3 Z) ↔ 14 ≤ v := by
  simp only [literal (z:=z) (show 3 ≤ 4 by decide)]
  exact axisFourExample hz hm c v

/- No unused direction among the two selected ones. The spare ordinary
label shares a direction and the sum of all three caps is exactly 2h. -/
include hz hm in
example (c : Fin 4) :
    ∃ Z G, words z m (fun i : Fin 3 => if i = 2 then 0 else 1) 1 c Z G ∧
      ordered [0,1,1] Z ∧ Minimum 3 Z := by
  simp only [literal (z:=z) (show 3 ≤ 3 by decide)]
  apply (axisClassification hz hm (h:=1) (by decide) (d:=3) (by decide) (by decide)
    (fun i => if i = 2 then 0 else 1) c (slots:=[0,1,1]) rfl).mpr
  exact ⟨by decide,.inr (.inl (by decide))⟩

example : axisThreshold 3 (fun _ : Fin 3 => 3) = 1 ∧
    axisThreshold 4 (fun i : Fin 4 => [8,8,8,0][i.val]!) = 6 ∧
    axisThreshold 4 (fun i : Fin 4 => [8,6,5,5][i.val]!) = 4 ∧
    axisThreshold 5 (fun i : Fin 4 => if i = 0 then 12 else 0) = 6 ∧
    axisThreshold 4 (cornerCaps 13) = 6 := by decide
/- Both tensors in the reversal example meet the pure single-star word rule. -/
include hz hm in
example :
    ∃ Z G T H : Tensor (Fin 3) (Fin 4) K,
      words z m (fun _ => 4) 6 3 Z G ∧ ordered [0,0,1] Z ∧ Minimum 3 Z ∧
      (∀ L : List (Fin 3), L.Perm [0,1,1] → ¬ ordered L Z) ∧
      T ≠ Z ∧ words z m (fun _ => 4) 6 3 T H ∧ ordered [0,1,1] T ∧ Minimum 3 T := by
  obtain ⟨Z,G,_,ok,r,opt,_,_,no,T,H,ne,ok',r',opt'⟩ := fixedPureThree hz hm
  simp only [literal (z:=z) (show 3 ≤ 3 by decide)]
  exact ⟨Z,G,T,H,ok,r,opt,no,ne,ok',r',opt'⟩

end AxisAudit

/- The full-alphabet test, without using a preferred deletion label.
The admissible set W and the exponents are both indexed by words. -/
namespace AlphabetAudit
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h n d : Nat}
variable (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h) (hd : 3 ≤ d) (hn : 3 ≤ n)
variable (W : (Fin d → Fin n) → Prop) (b : (Fin d → Fin n) → Nat)
variable (L : List (Fin d))

def terms (z : Int → K) (m : Int) (W : (Fin d → Fin n) → Prop)
    (b : (Fin d → Fin n) → Nat) (h : Nat) (Z G : Tensor (Fin d) (Fin n) K) : Prop :=
  (∀ y, ∃ k : Int, G y = z (m^h*k)) ∧
  (∀ x, Z (fun _ => x) + G (fun _ => x) = 1) ∧
  ∀ y i j, y i ≠ y j → Z y + G y ≠ 0 →
    W y ∧ (∀ x, ∃ i, y i = x) ∧ ∃ k : Int, z (m ^ b y) * (Z y + G y) = z k

/- Write the word as distinct labels on the specified axes, with a single
remaining label everywhere else. Surjectivity follows by counting. -/
include hz hm hh hd hn in
example (len : L.length = n-1) :
    (∃ Z G, terms z m W b h Z G ∧ ordered L Z ∧ Minimum (n-1) Z) ↔
    L.Nodup ∧ ∃ y t, W y ∧ (∃ i, i ∉ L) ∧ (t :: L.map y).Nodup ∧
      (∀ i, i ∉ L → y i = t) ∧ (n-1)*h ≤ b y := by
  refine (alphabetDirections hz hm hh hd hn (W:=W) (b:=b) len).trans ?_
  constructor
  · rintro ⟨nd,y,ok,all,⟨t,ord⟩,cost⟩
    refine ⟨nd,y,t,ok,?_,(alphabetLabels len ord all).1,?_,by rwa [len] at cost⟩
    · obtain ⟨i,e⟩ := all t; exact ⟨i,fun hi => (ord i).mp hi e⟩
    exact fun i out => Classical.byContradiction fun ne => out ((ord i).mpr ne)
  rintro ⟨nd,y,t,ok,⟨u,miss⟩,uniq,out,cost⟩
  have cover := listFull _ (indices n) uniq
    (by rw [indices_len,List.length_cons,List.length_map,len]; omega) (fun i _ => indices_mem i)
  have ord (i) : i ∈ L ↔ y i ≠ t :=
    ⟨fun hi eq => (List.nodup_cons.mp uniq).1 (List.mem_map.mpr ⟨i,hi,eq⟩),
      fun ne => Classical.byContradiction fun no => ne (out i no)⟩
  refine ⟨nd,y,ok,?_,⟨t,ord⟩,by rwa [len]⟩
  intro x
  rcases List.mem_cons.mp (cover x (indices_mem x)) with rfl|mem
  · exact ⟨u,out _ miss⟩
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨i,rfl⟩

include hz hm hh hd hn in
example (len : L.length = n-1) (Z G : Tensor (Fin d) (Fin n) K)
    (ok : terms z m W b h Z G) (real : ordered L Z) :
    L.Nodup ∧ ∃ y t, W y ∧ (∀ x, ∃ i, y i = x) ∧ (∀ i, i ∈ L ↔ y i ≠ t) ∧
      Z y + G y ≠ 0 ∧ ∀ e : Nat, (∃ k : Int, z (m^e)*(Z y + G y) = z k) → (n-1)*h ≤ e :=
  alphabetForced hz hm hh hd hn len ok real

include hz hm hh hd hn in
example :
    let pass := ∃ y t, W y ∧ (∀ x, ∃ i, y i = x) ∧
      ((indices d).filter (fun i => decide (y i ≠ t))).length = n-1 ∧ (n-1)*h ≤ b y
    let r := if pass then n-1 else n
    (∀ Z G, terms z m W b h Z G → ∀ k, Uses k Z → r ≤ k) ∧
    ∃ Z G, terms z m W b h Z G ∧ Uses r Z ∧ ∀ k, Uses k Z → r ≤ k :=
  alphabetMinimum hz hm hh hd hn W b

include hz hm hh hd in
example (W : (Fin d → Fin 3) → Prop) (b : (Fin d → Fin 3) → Nat) (i j : Fin d) :
    (∃ Z G, terms z m W b h Z G ∧ ordered [i,j] Z ∧ Minimum 2 Z) ↔
    i ≠ j ∧ ∃ y t, W y ∧ 2*h ≤ b y ∧ y i ≠ y j ∧ y i ≠ t ∧ y j ≠ t ∧
      ∀ k, k ≠ i → k ≠ j → y k = t :=
  alphabetThreeDirections hz hm hh hd W b i j

include hz hm hh hd in
example (few : d < n) (Z G : Tensor (Fin d) (Fin n) K) (ok : terms z m W b h Z G) :
    Uses n Z ∧ ∀ k, Uses k Z → n ≤ k :=
  alphabetMoreLabels hz hm hh hd few ok

include hz hm in
example (four : 4 ≤ d) (two : 2 ≤ h) (w c : Fin d) (a : Fin d → Nat)
    (nd : L.Nodup) (len : L.length = d-1) (out : w ∉ L)
    (cap : ∀ i ∈ L, a i ≤ 1) (sum : total a L = 2) :
    (∃ Z G, AxisAudit.words z m a h c Z G ∧ ordered L Z ∧ Minimum (d-1) Z) ↔
      (d-1)*h ≤ a w + 1 := by
  simp only [AxisAudit.literal (z:=z) (show 3 ≤ d by omega)]
  exact axisTwoUnitDirections hz hm four two nd len out cap sum c

include hz hm hh in
example (four : 4 ≤ d) (w c : Fin d) (a : Fin d → Nat) (s : Nat) (small : 2*s ≤ h)
    (nd : L.Nodup) (len : L.length = d-1) (out : w ∉ L)
    (zero : ∃ i ∈ L, a i = 0) (top : ∃ i ∈ L, a i = s)
    (cap : ∀ i ∈ L, a i ≤ s) (sum : total a L = 2*s) :
    (∃ Z G, AxisAudit.words z m a h c Z G ∧ ordered L Z ∧ Minimum (d-1) Z) ↔
      (d-1)*h ≤ a w + s := by
  obtain ⟨i,hi,eq⟩ := top
  have lo : a i ≤ axisMax a L := axisMax_le.mp (Nat.le_refl _) i hi
  have peak : axisMax a L = s := Nat.le_antisymm (axisMax_le.mpr cap) (eq ▸ lo)
  simp only [AxisAudit.literal (z:=z) (show 3 ≤ d by omega)]
  exact axisDoublePeak hz hm four hh nd len out (by omega) zero peak sum c

/- The same word is sufficient at cap 6 and fails at 5. Even at cap 6
moving the third direction to a repeated label loses feasibility. -/
def pattern5 (i : Fin 5) : Fin 4 := [0,1,2,3,3][i.val]!

include hz hm in
example :
    let fits := fun (e : Nat) (L : List (Fin 5)) =>
      ∃ Z G, terms z m (· = pattern5) (fun _ => e) 2 Z G ∧ ordered L Z ∧ Minimum 3 Z
    fits 6 [0,1,2] ∧ ¬ fits 5 [0,1,2] ∧ ¬ fits 6 [0,1,3] ∧ ¬ fits 6 [0,1,1] := by
  have test := fun e (L : List (Fin 5)) (len : L.length = 4-1) =>
    alphabetDirections hz hm (show 1 ≤ 2 by decide) (show 3 ≤ 5 by decide)
      (show 3 ≤ 4 by decide) (W:=(· = pattern5)) (b:=fun _ => e) len
  refine ⟨(test 6 [0,1,2] rfl).mpr ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · refine ⟨by decide,pattern5,rfl,?_,⟨3,by decide⟩,by decide⟩
    intro x
    have cover : ∀ t : Fin 4, t ∈ ([0,1,2,3] : List (Fin 5)).map pattern5 := by decide
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (cover x)
    exact ⟨i,rfl⟩
  · obtain ⟨_,_,_,_,_,cost⟩ := (test 5 [0,1,2] rfl).mp h
    exact (show ¬ (3*2 ≤ (5:Nat)) by decide) cost
  · obtain ⟨_,_,rfl,_,⟨t,ord⟩,_⟩ := (test 6 [0,1,3] rfl).mp h
    have diff := (ord 3).mp (by decide)
    exact (show (4:Fin 5) ∉ [0,1,3] by decide) ((ord 4).mpr diff)
  exact (show ¬ ([0,1,1] : List (Fin 5)).Nodup by decide) ((test 6 [0,1,1] rfl).mp h).1
end AlphabetAudit

namespace GapAudit
open ProfileAudit Diagonal.Laws
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h n d : Nat} {w l : Fin d}
variable (hz : IntegerMap z) (hm : 2 ≤ m) (L : List (Fin d)) (a : Fin d → Nat)

/- Identify the integer restriction directly on entries, including the
case of two or more stars. There is no nonzero denominator exponent there. -/
def integral (z : Int → K) (m : Int) (a : Fin d → Nat) (h : Nat) (c : Fin d)
    (Z G : Tensor (Fin d) (Fin d) K) : Prop :=
  (∀ y, ∃ k : Int, G y = z (m^h*k)) ∧
  (∀ x, Z (fun _ => x) + G (fun _ => x) = 1) ∧
  ∀ y, ∀ i j, y i ≠ y j → Z y + G y ≠ 0 →
    ((∃ k, y k = c) ∧ (∀ k, y k = c → ∀ t, t ≠ c → ¬ (∀ u, u ≠ k → y u = t))) ∧
    (∀ k, y k = c → (∀ u, u ≠ k → y u ≠ c) →
      ∃ p : Int, z (m ^ a k) * (Z y + G y) = z p) ∧
    ((¬ ∃ k, y k = c ∧ ∀ u, u ≠ k → y u ≠ c) → ∃ p : Int, Z y + G y = z p)

include hz hm in
example (hd : 3 ≤ d) (hh : 1 ≤ h) (nd : L.Nodup) (len : L.length = d-1)
    (out : w ∉ L) (hl : l ∈ L) (least : ∀ i ∈ L, a l ≤ a i) (c : Fin d) :
    let U := L.foldr (fun i u => max (a i) u) 0
    (∃ Z G, integral z m a h c Z G ∧ ordered L Z ∧ Minimum (d-1) Z) ↔
    h ≤ U ∨ (d-1)*h - total a L + (a l+U-h) ≤ a w := by
  simpa only [axisIntegral_words hz] using axisIntegralAll hz hm hd hh nd len out hl least c

include hz hm in
example (hd : 4 ≤ d) (nd : L.Nodup) (len : L.length = d-1) (out : w ∉ L) (hl : l ∈ L)
    (least : ∀ i ∈ L, a l ≤ a i) (cap : axisMax a L < h) (c : Fin d) :
    let U := L.foldr (fun i u => max (a i) u) 0
    let E := (d-1)*h - total a L + (a l+U-h)
    ((∃ Z G, AxisAudit.words z m a h c Z G ∧ ordered L Z ∧ Minimum (d-1) Z) ↔
        E + min h (a l+U) ≤ a w) ∧
    ((∃ Z G, integral z m a h c Z G ∧ ordered L Z ∧ Minimum (d-1) Z) ↔ E ≤ a w) := by
  simp only [AxisAudit.literal (z:=z) (show 3 ≤ d by omega)]
  simpa only [axisIntegral_words hz] using axisLowGap hz hm hd nd len out hl least cap c

/- State both cutoffs without referring to their definitions. -/
include hz hm in
example (hd : 4 ≤ d) (hh : 1 ≤ h) (nd : L.Nodup) (len : L.length = d-1)
    (out : w ∉ L) (hl : l ∈ L) (least : ∀ i ∈ L, a l ≤ a i) (c : Fin d) :
    let U := L.foldr (fun i u => max (a i) u) 0
    let pass := ∃ S : List (Fin d), S.Nodup ∧ S ≠ [] ∧ (∀ i ∈ S, i ∈ L) ∧
      S.length < d-1 ∧ S.length ≤ d-2 ∧ (S.length+1)*h ≤ total a S
    let p := if pass then 0 else (d-1)*h + a l + min h U - total a L
    let g := if h ≤ U then 0 else (d-1)*h - total a L + (a l + U - h)
    ((∃ Z G, AxisAudit.words z m a h c Z G ∧ ordered L Z ∧ Minimum (d-1) Z) ↔ p ≤ a w) ∧
    ((∃ Z G, integral z m a h c Z G ∧ ordered L Z ∧ Minimum (d-1) Z) ↔ g ≤ a w) := by
  simp only [AxisAudit.literal (z:=z) (show 3 ≤ d by omega)]
  simpa only [axisIntegral_words hz] using axisCutoffs hz hm hd hh nd len out hl least c

example (hd : 4 ≤ d) (hh : 1 ≤ h) (nd : L.Nodup) (len : L.length = d-1)
    (hl : l ∈ L) (least : ∀ i ∈ L, a l ≤ a i) :
    let p := axisPureCutoff a L l h
    let g := axisIntegralCutoff a L l h
    g ≤ p ∧ p-g ≤ (d-1)*h ∧
    (p-g = (d-1)*h ↔ ∃ u ∈ L, a u = h ∧ ∀ i ∈ L, i ≠ u → a i = 0) :=
  axisMaxGap hd hh nd len hl least

example (hh : 1 ≤ h) (nd : L.Nodup) (len : L.length = d-1)
    (hl : l ∈ L) (cap : axisMax a L = h) :
    let p := axisPureCutoff a L l h
    let g := axisIntegralCutoff a L l h
    g = 0 ∧ p-g = 2*h + total (fun i => h-a i) (L.erase l) ∧ 2*h ≤ p-g := by
  obtain ⟨zero,cost⟩ := axisCapGap hh nd len hl cap
  dsimp only
  omega

def highCaps (v : Nat) (i : Fin 4) : Nat := if i = 3 then v else if i = 0 then 3 else 4

/- The cheapest partner still needs two extra units. The gap is all of h. -/
include hz hm in
example (v : Nat) (c : Fin 4) :
    ((∃ Z G, AxisAudit.words z m (highCaps v) 5 c Z G ∧ ordered [0,1,2] Z ∧ Minimum 3 Z)
      ↔ 11 ≤ v) ∧
    ((∃ Z G, integral z m (highCaps v) 5 c Z G ∧ ordered [0,1,2] Z ∧ Minimum 3 Z)
      ↔ 6 ≤ v) := by
  have res := axisLowGap hz hm (d:=4) (h:=5) (w:=3) (l:=0) (slots:=[0,1,2])
    (a:=highCaps v) (by decide) (by decide) rfl (by decide) (by decide)
    (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> simp [highCaps])
    (by change 4 < 5; decide) c
  simp only [AxisAudit.literal (z:=z) (show 3 ≤ 4 by decide)]
  simpa only [axisIntegral_words hz] using res

/- At U = h an integral witness needs no budget on the missing axis. -/
include hz hm in
example (c : Fin 4) :
    let a := fun i : Fin 4 => if i = 3 then 0 else 5
    ∃ Z G, integral z m a 5 c Z G ∧ ordered [0,1,2] Z ∧ Minimum 3 Z := by
  let a := fun i : Fin 4 => if i = 3 then 0 else 5
  have test := axisIntegralAll hz hm (d:=4) (h:=5) (w:=3) (l:=0) (slots:=[0,1,2])
    (a:=a) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
    (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> decide) c
  simpa only [axisIntegral_words hz] using test.mpr (.inl (by decide))

/- Fix the observation, change only the lift. Spell out both arrays. -/
include hz hm in
example (hd : 3 ≤ d) (hh : 1 ≤ h) (e : Nat) (he : 2*h ≤ e) (j k : Fin d) (A B C : Fin n)
    (jk : j ≠ k) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) :
    let bit := fun (v w : Fin d → Fin n) => if w = v then (1:K) else 0
    let M := fun w : Fin d → Fin n => bit (fun _ => w k) w -
      powZ z m (-(e:Int)) * bit (fun i => if i = k then C else if i = j then B else A) w
    let G := fun w => z (m^h) * bit (fun i => if i = j then A else B) w +
      z (m^(e-h)) * bit (fun i => if i = k then A else C) w
    Minimum n M ∧ Minimum (n-1) (fun w => M w - G w) ∧
      ∀ w, ∃ t : Int, z (m^e) * (M w - (M w - G w)) = z (m^(e+h) * t) :=
  (axisSameResidue (a:=fun _ => e) hz hm hd hh he (Nat.le_refl _) jk ab ac bc).2.2

/- Keep Z fixed when the list of directions changes. -/
include hz hm in
example (hd : 3 ≤ d) (e : Nat) (he : 2*h ≤ e) (j k : Fin d) (A B C : Fin n)
    (jk : j ≠ k) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) (len : L.length = n-1) :
    let bit := fun (v w : Fin d → Fin n) => if w = v then (1:K) else 0
    let M := fun w : Fin d → Fin n => bit (fun _ => w k) w -
      powZ z m (-(e:Int)) * bit (fun i => if i = k then C else if i = j then B else A) w
    let G := fun w => z (m^h) * bit (fun i => if i = j then A else B) w +
      z (m^(e-h)) * bit (fun i => if i = k then A else C) w
    ordered L (fun w => M w - G w) ↔ j ∈ L ∧ k ∈ L :=
  axisFixedDirections hz hm hd he jk ab ac bc len

include hz in
example :
    let Z : Tensor (Fin 4) (Fin 4) K := axisFixedZ z 2 5 13 2 3 0 1 2
    let G : Tensor (Fin 4) (Fin 4) K := axisFixedG z 2 5 13 2 3 0 1 2
    AxisSupport z 2 (cornerCaps 13) 5 2 Z G ∧ Minimum 3 Z ∧
      Realizes [2,2,3] Z ∧ ¬ Realizes [0,1,2] Z ∧
      G (put (fun _ => 1) 2 0) = z 32 ∧ G (put (fun _ => 2) 3 0) = z 256 := by
  obtain ⟨ok,real,minimum⟩ := axisFixedWitness (slots:=[2,2,3]) (h:=5) (e:=13)
    (a:=cornerCaps 13) (k:=3) (j:=2) (A:=(0:Fin 4)) (B:=1) (C:=2) (m:=2) hz
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl (by decide) (by decide)
  have ne : (put (fun _ : Fin 4 => (1:Fin 4)) 2 0) ≠ put (fun _ => 2) 3 0 := fun e =>
    (show (1:Fin 4) ≠ 2 by decide) (congrFun e 0)
  refine ⟨ok,minimum,real,?_,?_,?_⟩
  · intro bad
    have iff := axisFourExample (z:=z) (m:=2) hz (by decide) (2:Fin 4) 13
    have bound := iff.mp ⟨_,_,ok,bad,minimum⟩
    omega
  · simp only [axisFixedG,alphabetPoint,if_true,if_neg ne,mulO,mulZ,addZ]
    rfl
  · simp only [axisFixedG,alphabetPoint,if_true,if_neg ne.symm,mulO,mulZ,addC (0:K),addZ]
    rfl

/- Four-axis height comparison. In the range left open by the single-row
test, the restrictions outside two or three planes supply the budget. -/
example (s h k a b c : Nat) (scale : 2*s ≤ h) (small : k ≤ h)
    (ha : a < h) (hb : b < h) (hc : c < h) (content : 3*h-2*s ≤ a+b+c)
    (ab : a+b < h+k) (ac : a+c < h+k) (bc : b+c < h+k) :
    let D := a+b+c-(3*h-2*s)
    let x := min k a
    let y := min k b
    let z := min k c
    h+k+2*D ≤ 2*(x+y) ∧ h+2*D ≤ x+y+z := by
  have bound := axisHeightFour (u:=0) (e:=3*h-2*s) ha hb hc small (.inl rfl)
    (by omega) (by omega)
  dsimp only at bound
  rcases bound with low|⟨_,_,_,_,pair,_,_,triple⟩
  · omega
  exact ⟨pair,triple⟩

end GapAudit

namespace RingAudit
open ProfileAudit
variable {d n h u q : Nat} {m D r : Int} {a : Fin d → Nat}
variable (L : List (Fin d)) (c : Fin n)

def single (m : Int) (u : Nat) (a : Fin d → Nat) (c : Fin n)
    (H : Tensor (Fin d) (Fin n) (Fin (q+1))) : Prop :=
  (∀ x, H (fun _ => x) = residue q (m^u)) ∧
  ∀ y i j, y i ≠ y j → H y ≠ 0 →
    ∃ k, y k = c ∧ (∀ l, l ≠ k → y l ≠ c) ∧
      (∃ r s, r ≠ k ∧ s ≠ k ∧ y r ≠ y s) ∧
      ∃ t : Fin (q+1), H y = residue q (m^(u-a k)) * t

example (hm : 2 ≤ m) (hh : 1 ≤ h) (hd : 3 ≤ d) (hn : 2 ≤ n)
    (cap : ∀ i, a i ≤ u) (size : m^(u+h) = (q:Int)+1) (len : L.length = n-1) :
    (∃ H : Tensor (Fin d) (Fin n) (Fin (q+1)), single m u a c H ∧ ordered L H) ↔
      AxisTable n a h L :=
  (axisResidueDirections hm hh hd hn cap size c len).trans (axisTable_iff hd len)

abbrev Four := Tensor (Fin 4) (Fin 4) (Fin 524288)

example (c : Fin 4) :
    ¬ ∃ H : Four, single 2 14 (cornerCaps 13) c H ∧ ordered [0,1,2] H :=
  fun r => (by decide : ¬ 14 ≤ 13) ((ringCornerFour (by decide) c).mp r)

example (c : Fin 4) :
    ∃ H : Four, single 2 14 (cornerCaps 14) c H ∧ ordered [0,1,2] H :=
  (ringCornerFour (by decide) c).mpr (by decide)

example (c : Fin 4) (H : Four) (mask : single 2 14 (cornerCaps 14) c H)
    (rep : ordered [0,1,2] H) :
    ∃ y, y 3 = c ∧ (∀ i, i ≠ 3 → y i ≠ c) ∧ ¬ ∃ t, H y = 2*t :=
  ringCornerOdd mask rep

end RingAudit

/- Literal tests for Section 11. In the common-witness assertions the
same Z occurs in both or all three lists. -/
namespace RefinementAudit
open ProfileAudit
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {b h d : Nat} {a : Fin d → Nat}
variable {slots : List (Fin d)} {w l : Fin d}

def middle (z : Int → K) (m : Int) (a : Fin d → Nat) (b h : Nat) (c : Fin d)
    (Z G : Tensor (Fin d) (Fin d) K) : Prop :=
  (∀ y, ∃ k : Int, G y = z (m^h*k)) ∧
  (∀ x, Z (fun _ => x) + G (fun _ => x) = 1) ∧
  ∀ y, ∀ i j, y i ≠ y j → Z y + G y ≠ 0 →
    ((∃ i, y i = c) ∧ (∀ i, y i = c → ∀ t, t ≠ c → ¬ (∀ j, j ≠ i → y j = t))) ∧
    (∀ k, y k = c → (∀ r, r ≠ k → y r ≠ c) →
      ∃ p : Int, z (m ^ a k) * (Z y + G y) = z p) ∧
    (¬ (∃ i, y i = c ∧ ∀ j, j ≠ i → y j ≠ c) → ∃ p : Int, Z y + G y = z (m^b*p))

example (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 4 ≤ d) (hb : 1 ≤ b) (bh : b ≤ h)
    (nd : slots.Nodup) (len : slots.length = d-1) (out : w ∉ slots)
    (hl : l ∈ slots) (least : ∀ i ∈ slots, a l ≤ a i)
    (cap : ∀ i ∈ slots, a i ≤ h) (c : Fin d) :
    let U := slots.foldr (fun i t => max (a i) t) 0
    (∃ Z G, middle z m a b h c Z G ∧ ordered slots Z) ↔
      (d-1)*h - total a slots + (a l + U + b - h) ≤ a w :=
  midDirections hz hm hd hb bh nd len out hl least (axisMax_le.mpr cap) c

example (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 4 ≤ d) (hh : 1 ≤ h) (bh : b ≤ h)
    (nd : slots.Nodup) (len : slots.length = d-1) (out : w ∉ slots)
    (hl : l ∈ slots) (least : ∀ i ∈ slots, a l ≤ a i)
    (cap : ∀ i ∈ slots, a i ≤ h) (c : Fin d) :
    let U := slots.foldr (fun i t => max (a i) t) 0
    (∃ Z G, middle z m a b h c Z G ∧ ordered slots Z) ↔
      (b = 0 ∧ U = h) ∨ (d-1)*h - total a slots + (a l + U + b - h) ≤ a w :=
  midLaw hz hm hd hh bh nd len out hl least (axisMax_le.mpr cap) c

example (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 4 ≤ d) (hh : 1 ≤ h) (bh : b ≤ h)
    (nd : slots.Nodup) (len : slots.length = d-1) (out : w ∉ slots)
    {u : Fin d} (hu : u ∈ slots) (peak : a u = h)
    (others : ∀ j ∈ slots, j ≠ u → a j = 0) (c : Fin d) :
    (∃ Z G, middle z m a b h c Z G ∧ ordered slots Z) ↔
      b = 0 ∨ (d-2)*h + b ≤ a w :=
  midOnePeak hz hm hd hh bh nd len out hu peak others c

example (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (c : Fin d) (Z : Tensor (Fin d) (Fin d) K) :
    (∃ G, middle z m a h h c Z G) ↔ ∃ G, AxisAudit.words z m a h c Z G := by
  simp only [AxisAudit.literal (z:=z) hd]
  exact midPure hz hm hh

example (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (a : Fin 3 → Nat) (cap : ∀ i, a i ≤ h) (c : Fin 4) :
    (∃ Z G, AxisAudit.words z m a h c Z G ∧ ordered [0,0,1] Z ∧ ordered [0,1,1] Z) ↔
      (∀ i, a i = h) ∧ ∃ t : Int, m^h ∣ t*t-t+1 := by
  simp only [AxisAudit.literal (z:=z) (d:=3) (by decide)]
  exact jointDirections hz hm hh cap c

example (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (a : Fin 3 → Nat) (cap : ∀ i, a i ≤ h) (c : Fin 4) :
    (∃ Z G, AxisAudit.words z m a h c Z G ∧ ordered [0,0,1] Z ∧ ordered [0,1,1] Z ∧
      ordered [0,1,2] Z) ↔ (∀ i, a i = h) ∧ ∃ t : Int, m^h ∣ t*t-t+1 := by
  simp only [AxisAudit.literal (z:=z) (d:=3) (by decide)]
  exact jointTriple hz hm hh cap c

example (hz : IntegerMap z) (c : Fin 4) :
    ∃ Z G, AxisAudit.words (d:=3) z 7 (fun _ => 1) 1 c Z G ∧ ordered [0,0,1] Z ∧ ordered [0,1,1] Z := by
  simp only [AxisAudit.literal (z:=z) (d:=3) (by decide)]
  exact (jointFinite (m:=7) (h:=1) (a:=fun _ => 1) hz (by decide) (by decide) (fun _ => Nat.le_refl _) c
    (q:=6) (by decide)).mpr ⟨fun _ => rfl,3,by decide⟩

example (hz : IntegerMap z) (c : Fin 4) :
    ¬ ∃ Z G, AxisAudit.words (d:=3) z 3 (fun _ => 2) 2 c Z G ∧ ordered [0,0,1] Z ∧ ordered [0,1,1] Z := by
  simp only [AxisAudit.literal (z:=z) (d:=3) (by decide)]
  intro existsBoth
  have e := (jointFinite (m:=3) (h:=2) (a:=fun _ => 2) hz (by decide) (by decide) (fun _ => Nat.le_refl _) c
    (q:=8) (by decide)).mp existsBoth
  obtain ⟨t,ht⟩ := e.2
  exact (by decide : ∀ t : Fin 9, t*t + residue 8 1 ≠ t) t ht

end RefinementAudit
