import SliceBase

/-! Finite products and linear expansion of a family of slices.
SliceBase provides the scalar laws and the slice relation. -/

namespace Bands
open Diagonal Diagonal.Laws
open scoped Classical
universe u
variable {K : Type u} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {P X A : Type} {s : Nat}
abbrev Tensor (A X : Type) (K : Type u) := (A → X) → K

def total (f : P → K) : List P → K
  | [] => 0
  | a :: l => f a + total f l

def prod (f : P → K) : List P → K
  | [] => 1
  | a :: l => f a * prod f l

theorem safeProd {E : K → Prop} (f : P → K) (l : List P) (safe : ∀ p, Safe E (f p)) :
    Safe E (prod f l) := by
  induction l with
  | nil => exact safeOne _
  | cons p l ih => exact (safe p).mul ih

theorem total_zero (l : List P) : total (fun _ => (0:K)) l = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [total,ih,addZ]

theorem shuffle (a b c d : K) : a + b + (c + d) = (a+c)+(b+d) := by
  rw [addA,← addA b c,addC b c,addA c b,addA]

theorem total_add (f g : P → K) (l : List P) :
    total (fun p => f p + g p) l = total f l + total g l := by
  induction l with
  | nil => rw [total,total,total,addZ]
  | cons _ _ ih => rw [total,total,total,ih,shuffle]

omit [Add K] [Sub K] [OfNat K 0] [Laws K] in
theorem prod_congr (l : List P) (f g : P → K) (h : ∀ p, p ∈ l → f p = g p) :
    prod f l = prod g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [prod,prod,h a (by simp), ih (fun p hp => h p (by simp [hp]))]

theorem isolate (l : List P) (nd : l.Nodup) (p : P) (hp : p ∈ l) :
    ∃ m : List P, m.Nodup ∧ (∀ j, j ∈ m ↔ j ∈ l ∧ j ≠ p) ∧
      ∀ f : P → K, prod f l = f p * prod f m := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hp with rfl | hl
    · refine ⟨l,nl,?_,fun _ => rfl⟩
      intro j
      by_cases e : j = p
      · simp [e,na]
      · simp [e]
    · obtain ⟨m,nm,mem,eq⟩ := ih nl hl
      have ne : a ≠ p := fun e => na (e.symm ▸ hl)
      refine ⟨a::m,List.nodup_cons.mpr ⟨fun h => na ((mem _).mp h).1,nm⟩,?_,?_⟩
      · intro j
        by_cases e : j = a
        · simp [e,ne]
        · simp [e,mem]
      · intro f
        rw [prod,eq,prod,Diagonal.swap]

/-- A single slice, with the independent factor kept as a function on full tuples. -/
structure Piece (A X : Type) (K : Type u) where
  axis : A
  first : X → K
  rest : Tensor A X K
  away : Away axis rest

def Piece.value (b : Piece A X K) (x : A → X) := b.first (x b.axis) * b.rest x

/-- Every linear functional that kills all these pieces kills their sum.
The pieces are chosen once and for all slots. -/
theorem present {T : Tensor A X K} (h : Uses s T) :
    ∃ B : Fin s → Piece A X K, ∀ F : Tensor A X K → K,
      F (fun _ => 0) = 0 →
      (∀ f g, F (fun x => f x + g x) = F f + F g) →
      (∀ i, F (B i).value = 0) → F T = 0 := by
  induction h with
  | nil => exact ⟨Fin.elim0,fun _ z _ _ => z⟩
  | @cons s T a f g e _ ih =>
    obtain ⟨B, hb⟩ := ih
    let b : Piece A X K := ⟨a,f,g,e⟩
    refine ⟨Fin.cases b B,?_⟩
    intro F z lin van
    have h₁ : F b.value = 0 := van 0
    have h₂ := hb F z lin (fun i => van i.succ)
    change F (fun x => b.value x + T x) = 0
    rw [lin,h₁,h₂]
    exact addZ _

end Bands
