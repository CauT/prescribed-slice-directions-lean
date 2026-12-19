import SplitScale

/-! Divisibility in products and in a single summand isolated by an
annihilating tensor contraction. -/
namespace Star
open Diagonal Diagonal.Laws Bands
variable {A X K : Type}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {s : Scale K} {i j : Int} {al : List A}

theorem levelUniform (al : List A) (v : A → K) (hv : ∀ i, i ∈ al → Level s j (v i)) :
    Level s ((al.length : Int)*j) (prod v al) := by
  induction al with
  | nil => simpa [prod] using s.one
  | cons p l ih =>
    have tail := ih (fun i hi => hv i (List.mem_cons_of_mem _ hi))
    rw [List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul,Int.add_comm]
    exact (hv p (List.mem_cons_self ..)).mul tail

theorem levelProd (al : List A) (v : A → K) (hv : ∀ i, i ∈ al → Level s 0 (v i)) :
    Level s 0 (prod v al) := by
  simpa using levelUniform al v hv

theorem levelAt (nd : al.Nodup) (all : ∀ i, i ∈ al) (v : A → K)
    (hv : ∀ i, Level s 0 (v i)) (t : A) (ht : Level s j (v t)) :
    Level s j (prod v al) := by
  obtain ⟨m,_,_,split⟩ := isolate (K:=K) al nd t (all t)
  rw [split]
  exact ht.times (levelProd m v (fun i _ => hv i))

theorem levelTwo (nd : al.Nodup) (all : ∀ i, i ∈ al) (v : A → K)
    (hv : ∀ i, Level s 0 (v i)) (u t : A) (ne : u ≠ t)
    (hu : Level s i (v u)) (ht : Level s j (v t)) :
    Level s (i+j) (prod v al) := by
  obtain ⟨m,nm,mem,first⟩ := isolate (K:=K) al nd u (all u)
  obtain ⟨l,_,_,second⟩ := isolate (K:=K) m nm t ((mem t).mpr ⟨all t,Ne.symm ne⟩)
  rw [first,second]
  exact hu.mul (ht.times (levelProd l v (fun a _ => hv a)))

theorem levelMany (nd : al.Nodup) (all : ∀ i, i ∈ al) (v : A → K)
    (t : A) (ht : Level s 0 (v t)) (hv : ∀ i, i ≠ t → Level s j (v i)) :
    Level s (((al.length-1 : Nat) : Int)*j) (prod v al) := by
  obtain ⟨m,nm,mem,split⟩ := isolate (K:=K) al nd t (all t)
  letI := Classical.typeDecidableEq A
  have eq (x) : x ∈ m ↔ x ∈ al.erase t := by rw [mem,nd.mem_erase_iff,and_comm]
  have len : m.length = (al.erase t).length := Nat.le_antisymm
    (Strip.count nm (fun x => (eq x).mp))
    (Strip.count (nd.erase t) (fun x => (eq x).mpr))
  rw [List.length_erase_of_mem (all t)] at len
  rw [split,← len]
  exact (levelUniform m v (fun a ha => hv a ((mem a).mp ha).2)).left ht

variable {T : Tensor A X K} {l : List X} {bs : List (Piece A X K)} {c : X}

/-- Isolate a summand without bounding the individual factors. -/
theorem levelTest (sheet : Sheet bs T l c al) (w : A → X → K)
    (kill : ∀ i, Perp (c::l) (factors bs i) (w i)) (t : A → X)
    (rest : ∀ y, y ≠ t → Level s j (T y * prod (fun i => w i (y i)) al)) :
    Level s j (T t * prod (fun i => w i (t i)) al) :=
  contractionTest sheet w kill t _ (s.zero j) Level.add Level.sub rest

end Star
