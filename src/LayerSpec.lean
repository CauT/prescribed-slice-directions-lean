import SplitTest
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat}

theorem intPowerLarge (hm : 2 ≤ m) (hh : 1 ≤ h) : 2 ≤ m^h := by
  cases h with
  | zero => omega
  | succ t =>
    have ge := Int.mul_le_mul_of_nonneg_right (intPowerPos hm t) (show 0 ≤ m by omega)
    rw [Int.zero_add,Int.one_mul] at ge
    exact Int.le_trans hm ge

theorem peel (r s : K) : r-(r-s)=s := subSub r s

theorem liveFactor {S : List A} (nd : S.Nodup) (v : A → K) (ne : prod v S ≠ 0)
    (i) (hi : i ∈ S) : v i ≠ 0 := by
  obtain ⟨_,_,_,step⟩ := isolate (K:=K) S nd i hi
  intro z
  exact ne (by rw [step,z,mulC,mulZ])

theorem prodPerm (f : A → K) {S T : List A} (p : S.Perm T) : prod f S = prod f T := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [prod,prod,ih]
  | swap _ _ _ => exact swap _ _ _
  | trans _ _ ih jh => exact ih.trans jh

theorem leTotal (p : A → Nat) {S : List A} {i : A} (hi : i ∈ S) :
    p i ≤ total p S := by
  induction hi with
  | head => exact Nat.le_add_right _ _
  | tail _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem graphMonoTotal {S : List A} {p q : A → Nat} (le : ∀ i ∈ S, p i ≤ q i) :
    total p S ≤ total q S := by
  induction S with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    exact Nat.add_le_add (le _ (List.mem_cons_self ..)) (ih (fun i hi => le i (List.mem_cons_of_mem _ hi)))

theorem graphConstTotal (u : Nat) (S : List A) :
    total (fun _ => u) S = u * S.length := by
  induction S with
  | nil => simp [total]
  | cons x S ih => rw [total,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

abbrev Budget (A : Type) := (A → Prop) → Nat

def one (b : Budget A) (i : A) := b (fun j => j ≠ i)
def two (b : Budget A) (i j : A) := b (fun k => k ≠ i ∧ k ≠ j)
def delta (b : Budget A) (h : Nat) (i : A) := h - one b i

def Fits (b : Budget A) (h N : Nat) (S : List A) : Prop :=
  (S.length < N ∧ total (delta b h) S ≤ b (· ∈ S)) ∨
  (S.length = N ∧ ∃ t : A → Nat, total t S ≤ b (· ∈ S) ∧
    ∀ i ∈ S, delta b h i ≤ t i ∧ ∃ j ∈ S, i ≠ j ∧ h ≤ t i + t j + two b i j)

def Pattern (b : Budget A) (h : Nat) (slots : List A) : Prop :=
  (∃ i ∈ slots, (∀ j ∈ slots, j = i) ∧ h ≤ b (· = i)) ∨
  ((∃ i ∈ slots, ∃ j ∈ slots, i ≠ j) ∧ ∃ S : List A, S.Nodup ∧ S ≠ [] ∧
    (∃ i, i ∉ S) ∧ (∀ i ∈ S, i ∈ slots) ∧ Fits b h slots.length S)

/-- All ordinary-axis sets, including empty and full, can be given budgets.
The two redundant budgets cannot affect the answer. -/
def Valid (z : Int → K) (m : Int) (b : Budget A) (h : Nat)
    (c : X) (Z G : Tensor A X K) : Prop :=
  (∀ y, ∃ k : Int, z (m ^ b (fun i => y i ≠ c)) * Z y = z k) ∧
  (∀ y, Multiple z (m^h) (G y)) ∧
  (∀ x, Z (fun _ => x) + G (fun _ => x) = 1) ∧
  (∀ y, ∀ i j, y i ≠ y j → Z y + G y ≠ 0 → Allowed c y)

def Realizes (slots : List A) (Z : Tensor A X K) : Prop :=
  ∃ bs : List (Piece A X K), bs.map Piece.axis = slots ∧ Represents bs Z

noncomputable def countBudget (d : Nat) (b : Nat → Nat) : Budget (Fin d) :=
  fun P => b ((indices d).filter (fun i => decide (P i))).length

theorem axisPermFacts {A : Type} {S T : List A} (p : S.Perm T) :
    S.length = T.length ∧ (∀ i, i ∈ S ↔ i ∈ T) ∧ (T.Nodup → S.Nodup) := by
  induction p with
  | nil => exact ⟨rfl,fun _ => Iff.rfl,id⟩
  | cons x _ ih =>
    refine ⟨by simp [ih.1],fun i => by simp only [List.mem_cons,ih.2.1],?_⟩
    intro nt
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp nt
    exact List.nodup_cons.mpr ⟨fun h => nx ((ih.2.1 _).mp h),ih.2.2 nd⟩
  | swap x y l =>
    refine ⟨rfl,fun i => by simp only [List.mem_cons,or_left_comm],?_⟩
    simp only [List.nodup_cons,List.mem_cons,not_or]
    rintro ⟨⟨xy,nx⟩,ny,nd⟩
    exact ⟨⟨Ne.symm xy,ny⟩,nx,nd⟩
  | trans _ _ ih jh =>
    exact ⟨ih.1.trans jh.1,fun i => (ih.2.1 i).trans (jh.2.1 i),fun nt => ih.2.2 (jh.2.2 nt)⟩

end Layer
