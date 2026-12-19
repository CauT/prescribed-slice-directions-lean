import LayerNecessary
import GraphDirections

/-! Common support conventions and rank facts for all three models. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat}

variable {B : Budget (Fin d)} {c : Fin n} {slots : List (Fin d)} {a b : Nat}
variable {Z G : Tensor (Fin d) (Fin n) K}

/-- The manuscript formulation tests only the nonzero off-diagonal entries
of M = Z + G. In particular its statement is independent of the two
arbitrary budgets for the empty set and the entire set of axes. -/
def Supported (z : Int → K) (m : Int) (B : Budget A) (h : Nat)
    (c : X) (Z G : Tensor A X K) : Prop :=
  (∀ y, Multiple z (m^h) (G y)) ∧
  (∀ x, Z (fun _ => x) + G (fun _ => x) = 1) ∧
  ∀ y, ∀ i j, y i ≠ y j → Z y + G y ≠ 0 →
    Allowed c y ∧ ∃ k : Int, z (m ^ B (fun i => y i ≠ c)) * (Z y + G y) = z k

theorem support_iff (hz : IntegerMap z) (hd : 3 ≤ d) :
    Valid z m B h c Z G ↔ Supported z m B h c Z G := by
  constructor
  · rintro ⟨grid,big,diag,allow⟩
    refine ⟨big,diag,?_⟩
    intro y i j ne nz
    obtain ⟨u,hu⟩ := grid y
    obtain ⟨v,hv⟩ := big y
    exact ⟨allow y i j ne nz,u + m^B (fun i => y i ≠ c)*(m^h*v),
      by rw [dist,hu,hv,hz.add,← hz.mul]⟩
  · rintro ⟨big,diag,off⟩
    refine ⟨?_,big,diag,fun y i j ne nz => (off y i j ne nz).1⟩
    intro y
    let q := m^B (fun i => y i ≠ c)
    apply denominatorAt hz (⟨0,by omega⟩ : Fin d) big diag
    intro j ne nz
    obtain ⟨u,hu⟩ := (off y j _ ne nz).2
    obtain ⟨v,hv⟩ := big y
    rw [dist] at hu
    exact ⟨u-q*(m^h*v),by rw [hz.sub,hz.mul,← hv,← hu,addSub]⟩

omit [Laws K] [Sub K] [OfNat K 1] in
theorem Realizes.uses (real : Realizes slots Z) : Uses slots.length Z := by
  obtain ⟨ps,rfl,rep⟩ := real
  rw [List.length_map,funext rep]
  clear rep
  induction ps with
  | nil => exact .nil
  | cons p ps ih => exact .cons _ _ _ p.away ih

theorem profileLower (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h) (hd : 3 ≤ d)
    (ok : Supported z m B h c Z G) (k) (u : Uses k Z) : n-1 ≤ k := by
  by_cases small : k ≤ n-1
  · obtain ⟨ps,size,rep⟩ := obtainPieces u
    have := (setup hz hm hh hd ((support_iff hz hd).mpr ok) rep (by omega)).1
    omega
  omega

theorem splitSupport (hz : IntegerMap z) (hd : 3 ≤ d) :
    SplitOnSupport z m a b h c Z G ↔ Supported z m (splitBudget d a b) h c Z G :=
  (splitAdmissibleIff hz (⟨0,by omega⟩ : Fin d)).symm.trans
    ((splitValid hd).symm.trans (support_iff hz hd))

/-- Direct condition on M. There is no permitted multi-star correction
at off-diagonal positions, even with integral coefficients. -/
def Pure (z : Int → K) (m : Int) (a h : Nat) (c : X) (Z G : Tensor A X K) : Prop :=
  (∀ y, Multiple z (m^h) (G y)) ∧
  (∀ x, Z (fun _ => x) + G (fun _ => x) = 1) ∧
  ∀ y, ∀ i j, y i ≠ y j → Z y + G y ≠ 0 →
    Solo c y ∧ Allowed c y ∧ ∃ k : Int, z (m^a) * (Z y + G y) = z k

theorem pure_iff (hz : IntegerMap z) (hd : 3 ≤ d) :
    SingleSupport z m a h c Z G ↔ Pure z m a h c Z G := by
  rw [SingleSupport,splitSupport hz hd]
  constructor
  · rintro ⟨⟨big,diag,off⟩,one⟩
    refine ⟨big,diag,?_⟩
    intro y i j ne nz
    have solo := one y i j ne nz
    have ok := off y i j ne nz
    rw [budgetSolo hd,if_pos solo] at ok
    exact ⟨solo,ok⟩
  · rintro ⟨big,diag,off⟩
    refine ⟨⟨big,diag,?_⟩,fun y i j ne nz => (off y i j ne nz).1⟩
    intro y i j ne nz
    obtain ⟨solo,ok⟩ := off y i j ne nz
    rw [budgetSolo hd,if_pos solo]
    exact ok


/-- A common fallback for any restriction on the nonzero off-diagonal words. -/
theorem diagonalPair (hz : IntegerMap z) (hd : 3 ≤ d) (n : Nat) (m : Int) (h : Nat) :
    ∃ Z G : Tensor (Fin d) (Fin n) K, (∀ y, Multiple z (m^h) (G y)) ∧
      (∀ x, Z (fun _ => x) + G (fun _ => x) = 1) ∧
      ∀ y i j, y i ≠ y j → Z y + G y ≠ 0 → False := by
  let i : Fin d := ⟨0,by omega⟩
  let D := fun y : Fin d → Fin n => if ∀ k, y k = y i then (1:K) else 0
  refine ⟨D,fun _ => 0,fun _ => ⟨0,by rw [Int.mul_zero,hz.zero]⟩,fun x => ?_,?_⟩
  · rw [addZ]; exact if_pos (fun _ => rfl)
  intro y j k diff live
  exact live (by rw [addZ]; exact if_neg fun e => diff ((e j).trans (e k).symm))

theorem alongRows (hd : 3 ≤ d) (T : Tensor (Fin d) (Fin n) K) : Uses n T := by
  simpa only [indices_mem,if_true,indices_len] using
    rows T ⟨0,by omega⟩ (indices n) (indices_nd n)

/-- Once the floor is n-1, optimizing over all tensors reduces to one
existential test on lists. The fallback tensor is only needed on failure. -/
theorem minimumByDirections (hd : 3 ≤ d)
    {R : Tensor (Fin d) (Fin n) K → Tensor (Fin d) (Fin n) K → Prop}
    {F : List (Fin d) → Prop} {P : Prop} [Decidable P]
    (nonempty : ∃ Z G, R Z G)
    (floor : ∀ Z G, R Z G → ∀ k, Uses k Z → n-1 ≤ k)
    (directions : ∀ L, L.length = n-1 →
      ((∃ Z G, R Z G ∧ Realizes L Z ∧ Minimum (n-1) Z) ↔ F L))
    (free : (∃ L : List (Fin d), L.length = n-1 ∧ F L) ↔ P) :
    let r := if P then n-1 else n
    (∀ Z G, R Z G → ∀ k, Uses k Z → r ≤ k) ∧
    ∃ Z G, R Z G ∧ Minimum r Z := by
  by_cases yes : P
  · rw [if_pos yes]
    obtain ⟨L,len,fit⟩ := free.mpr yes
    obtain ⟨Z,G,ok,_,opt⟩ := (directions L len).mpr fit
    exact ⟨floor,Z,G,ok,opt⟩
  rw [if_neg yes]
  have lower (Z G) (ok : R Z G) (k) (uses : Uses k Z) : n ≤ k := by
    apply Nat.le_of_not_lt
    intro lt
    obtain ⟨ps,size,rep⟩ := obtainPieces uses
    have low := floor _ _ ok
    have len : (ps.map Piece.axis).length = n-1 := by
      rw [List.length_map]; have := low k uses; omega
    have real : Realizes (ps.map Piece.axis) Z := ⟨ps,rfl,rep⟩
    exact yes (free.mp ⟨_,len,(directions _ len).mp ⟨Z,G,ok,real,len ▸ real.uses,low⟩⟩)
  obtain ⟨Z,G,ok⟩ := nonempty
  exact ⟨lower,Z,G,ok,alongRows hd Z,lower _ _ ok⟩

end Layer
