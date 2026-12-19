import AlphabetLower
import AlphabetBuild
import AlphabetThree
import AxisRigid
import RingDirections

/-! Full-alphabet words with independent budgets. The mask W may exclude
any number of words. Entries of G are unrestricted multiples of m^h. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n h : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int}
variable {W : (Fin d → Fin n) → Prop} {b : (Fin d → Fin n) → Nat}
variable {slots : List (Fin d)} {Z G : Tensor (Fin d) (Fin n) K}

/-- Exact prescribed-list test, including all multiplicities. -/
theorem alphabetDirections (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : 3 ≤ n) (len : slots.length = n-1) :
    (∃ Z G : Tensor (Fin d) (Fin n) K, AlphabetSupport z m W b h Z G ∧
      Realizes slots Z ∧ Minimum (n-1) Z) ↔ AlphabetFit W b h slots := by
  constructor
  · rintro ⟨Z,G,ok,real,_⟩
    exact alphabetNecessary hz hm hh hd hn len ok real
  intro fit
  obtain ⟨Z,G,ok,real⟩ := alphabetBuild hz hm hd hn len fit
  exact ⟨Z,G,ok,real,len ▸ real.uses,alphabetLower hz hm hh hd hn ok⟩

theorem alphabetThreeDirections (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (W : (Fin d → Fin 3) → Prop) (b : (Fin d → Fin 3) → Nat) (i j : Fin d) :
    (∃ Z G : Tensor (Fin d) (Fin 3) K, AlphabetSupport z m W b h Z G ∧
      Realizes [i,j] Z ∧ Minimum 2 Z) ↔
    i ≠ j ∧ ∃ y t, W y ∧ 2*h ≤ b y ∧ y i ≠ y j ∧ y i ≠ t ∧ y j ≠ t ∧
      ∀ k, k ≠ i → k ≠ j → y k = t :=
  (alphabetDirections hz hm hh hd (Nat.le_refl 3) (slots:=[i,j]) rfl).trans (alphabetThree hd)

/-- Without a prescribed list, count the positions differing from t. -/
def AlphabetPass (W : (Fin d → Fin n) → Prop) (b : (Fin d → Fin n) → Nat) (h : Nat) :=
  ∃ y t, W y ∧ (∀ x, ∃ i, y i = x) ∧
    ((indices d).filter (fun i => decide (y i ≠ t))).length = n-1 ∧ (n-1)*h ≤ b y

theorem alphabetFree :
    (∃ slots, slots.length = n-1 ∧ AlphabetFit W b h slots) ↔ AlphabetPass W b h := by
  constructor
  · rintro ⟨slots,len,nd,y,allow,all,⟨t,ord⟩,cost⟩
    refine ⟨y,t,allow,all,?_,by rwa [len] at cost⟩
    have perm := Tabulate.permExt _ slots ((indices_nd d).filter (fun i => decide (y i ≠ t)))
      nd (fun i => by simp [indices_mem,ord])
    exact (axisPermFacts perm).1.trans len
  rintro ⟨y,t,allow,all,len,cost⟩
  exact ⟨_,len,(indices_nd d).filter _,y,allow,all,⟨t,fun i => by simp [indices_mem]⟩,by rwa [len]⟩

theorem alphabetMinimum (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : 3 ≤ n) (W : (Fin d → Fin n) → Prop) (b : (Fin d → Fin n) → Nat) :
    let r := if AlphabetPass W b h then n-1 else n
    (∀ Z G : Tensor (Fin d) (Fin n) K, AlphabetSupport z m W b h Z G →
      ∀ k, Uses k Z → r ≤ k) ∧
    ∃ Z G : Tensor (Fin d) (Fin n) K, AlphabetSupport z m W b h Z G ∧ Minimum r Z := by
  obtain ⟨Z,G,mul,diag,off⟩ := diagonalPair hz hd n m h
  exact minimumByDirections hd (R:=AlphabetSupport z m W b h)
    ⟨Z,G,mul,diag,fun y i j ne nz => False.elim (off y i j ne nz)⟩
    (fun _ _ => alphabetLower hz hm hh hd hn)
    (fun _ => alphabetDirections hz hm hh hd hn) alphabetFree

theorem alphabetFull (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : 3 ≤ n) (no : ¬ AlphabetPass W b h)
    (ok : AlphabetSupport z m W b h Z G) : Minimum n Z := by
  have result := (alphabetMinimum hz hm hh hd hn W b).1 _ _ ok
  rw [if_neg no] at result
  exact ⟨alongRows hd Z,result⟩

theorem alphabetMoreLabels (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (lt : d < n) (ok : AlphabetSupport z m W b h Z G) : Minimum n Z :=
  alphabetFull hz hm hh hd (by omega)
    (fun yes => by obtain ⟨_,_,fit⟩ := alphabetFree.mpr yes; exact alphabetTooFew lt fit) ok

end Layer
