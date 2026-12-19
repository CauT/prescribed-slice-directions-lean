import LayerPick
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat}
variable {s : Scale K} {b : Budget A} {H : Int} {c : X} {T : Tensor A X K}
variable {l : List X} {al : List A} {bs : List (Piece A X K)}
variable {B : Bench s b H c T bs l al}
variable {S : List A} {y : A → X}

omit [Laws K] in
theorem Pick.distinct (p : Pick B S y) : (S.map y).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun hi hj ne eq => ne (B.unique (p.piv _ hi) (eq.symm ▸ p.piv _ hj))) p.nd)

omit [Laws K] in
theorem Pick.inList (p : Pick B S y) : ∀ t ∈ S.map y, t ∈ l := by
  intro t ht
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  exact B.mem (p.piv i hi).1

omit [Laws K] in
theorem Pick.bound (p : Pick B S y) : S.length ≤ l.length := by
  simpa using Strip.count p.distinct p.inList

omit [Laws K] in
theorem Pick.only (p : Pick B S y) (len : l.length ≤ S.length) :
    ∀ i t, B.piv i t → t = y i := by
  intro i t pt
  have mem := listFull (S.map y) l p.distinct (by simpa using len) p.inList _ (B.mem pt.1)
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  rw [B.unique pt (p.piv j hj)]

omit [Laws K] in
theorem Pick.budget (p : Pick B S y) :
    Level s (-(b (· ∈ S):Int)) (T y) := by
  have eq : (fun i => y i ≠ c) = (· ∈ S) := funext fun i => propext (p.ord i).symm
  have g := B.grid y
  rwa [eq] at g

theorem Pick.cost (p : Pick B S y) :
    ¬ Level s ((b (· ∈ S):Int)+1) (prod (fun i => B.S i (y i)) S) :=
  fun lev => p.small ((p.budget.mul lev).down (by omega))

theorem powBound (s : Scale K) (j : Int) (f : A → K) (xs : List A)
    (hf : ∀ i ∈ xs, Level s j (f i)) : Level s ((xs.length:Int)*j) (prod f xs) :=
  levelUniform xs f hf

theorem splitErase {i : A} (nd : S.Nodup) (hi : i ∈ S) (f : A → K) :
    prod f S = f i * prod f (S.erase i) := by
  clear nd
  exact (prodPerm f (Tabulate.permErase i S hi)).symm

end Layer
