import GraphForest
/-! Rounding the multiplicative bounds directly in an ordered filtration.
Only the heaviest pair of each star needs the two-coordinate estimate. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A : Type} {b : Budget A} {h : Nat} {S T : List A}

variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {s : Scale K} {f : A → K}

private theorem appendProd (f : A → K) (S T : List A) :
    prod f (S++T) = prod f S * prod f T := by
  induction S with
  | nil => rw [List.nil_append,prod,mulC,mulO]
  | cons x S ih => rw [List.cons_append,prod,prod,ih,mulA]

theorem levelTotal {r : A → Nat} (low : ∀ i ∈ S, Level s (r i) (f i)) :
    Level s (↑(total r S):Int) (prod f S) := by
  induction S with
  | nil => exact s.one
  | cons x S ih =>
    exact (low _ (List.mem_cons_self ..)).mul (ih (fun i hi => low i (List.mem_cons_of_mem _ hi)))

theorem Forest.product {w : Nat} {E : A → A → Prop} (F : Forest b h E S w)
    (low : ∀ i ∈ S, Level s (delta b h i) (f i))
    (edge : ∀ i j, E i j → Level s ((h:Int) - two b i j) (f i * f j)) :
    Level s (↑(total (delta b h) S + w) : Int) (prod f S) := by
  induction F with
  | nil => exact s.one
  | @step S x y L R w ns nr same link _ _ ih =>
    have lows := fun i hi => low i ((same i).mpr hi)
    have dx := lows x (by simp)
    have dy := lows y (by simp)
    have pa : Level s ((delta b h x:Int) + delta b h y + linkCost b h x y) (f x * f y) := by
      unfold linkCost
      have xy := edge _ _ link
      by_cases good : h ≤ delta b h x + delta b h y + two b x y
      · exact (dx.mul dy).down (by omega)
      · exact xy.down (by omega)
    have ll : Level s (↑(total (delta b h) L):Int) (prod f L) :=
      levelTotal (fun i hi => lows i (by simp [hi]))
    have rr := ih (fun i hi => lows i (by simp [hi]))
    rw [graphPermTotal _ ns nr same,prodPerm f (Tabulate.permExt _ _ ns nr same)]
    simp only [total,prod,graphAppendTotal,appendProd]
    rw [← mulA]
    exact (pa.mul (ll.mul rr)).down (by omega)

/-- Convert pairwise divisibility and a surviving product into an integer
assignment. No discreteness or real-valued normalization is assumed. -/
theorem roundPairs (nd : S.Nodup)
    (low : ∀ i ∈ S, Level s (delta b h i) (f i))
    (adj : ∀ i ∈ S, ∃ j ∈ S, i ≠ j ∧ Level s ((h:Int) - two b i j) (f i * f j))
    (small : ¬ Level s ((b (· ∈ S):Int)+1) (prod f S)) :
    ∃ t : A → Nat, total t S ≤ b (· ∈ S) ∧
      ∀ i ∈ S, delta b h i ≤ t i ∧ ∃ j ∈ S, i ≠ j ∧ h ≤ t i + t j + two b i j := by
  let edge := fun i j => Level s ((h:Int) - two b i j) (f i * f j)
  have sym (i j) (e : edge i j) : edge j i := by
    dsimp only [edge]
    rw [two_symm,mulC]; exact e
  obtain ⟨w,F⟩ := thinForest b h nd sym adj
  have high := F.product low (fun _ _ e => e)
  obtain ⟨t,eq,cov⟩ := F.assign
  refine ⟨t,?_,cov⟩
  exact Nat.le_of_not_lt fun bad => small (high.down (by omega))

end Layer
