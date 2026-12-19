import StarSpec
import Strip

/-! One distinguished label, with separate bounds on denominators at
single-star and multi-star entries. The restrictions on support are on Z+G. -/
namespace Star
open Diagonal Diagonal.Laws Bands Strip
open scoped Classical
variable {A X K : Type}

def Solo (c : X) (y : A → X) : Prop :=
  ∃ i, y i = c ∧ ∀ j, j ≠ i → y j ≠ c

variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1]
def SplitAdmissible (z : Int → K) (m : Int) (a b h : Nat) (c : X) (Z G : Tensor A X K) : Prop :=
  (∀ y, Solo c y → ∃ k : Int, z (m^a) * Z y = z k) ∧
  (∀ y, ¬ Solo c y → ∃ k : Int, z (m^b) * Z y = z k) ∧
  (∀ y, Multiple z (m^h) (G y)) ∧
  (∀ x, Z (fun _ => x) + G (fun _ => x) = 1) ∧
  (∀ y, ∀ i j, y i ≠ y j → Z y + G y ≠ 0 → Allowed c y)

/-- Only the two types of allowed off-diagonal positions have denominator bounds. -/
def SplitOnSupport (z : Int → K) (m : Int) (a b h : Nat) (c : X) (Z G : Tensor A X K) : Prop :=
  (∀ y, Allowed c y → (∃ i j, y i ≠ y j) →
    (Solo c y → ∃ k : Int, z (m^a) * Z y = z k) ∧
    ((∃ i j, i ≠ j ∧ y i = c ∧ y j = c) → ∃ k : Int, z (m^b) * Z y = z k)) ∧
  (∀ y, Multiple z (m^h) (G y)) ∧
  (∀ x, Z (fun _ => x) + G (fun _ => x) = 1) ∧
  (∀ y, ∀ i j, y i ≠ y j → Z y + G y ≠ 0 → Allowed c y)

/-- Single-star support is shared by the uniform and axis-dependent proofs. -/
def SingleSupport (z : Int → K) (m : Int) (a h : Nat) (c : X) (Z G : Tensor A X K) : Prop :=
  SplitOnSupport z m a 0 h c Z G ∧
    ∀ y, ∀ i j, y i ≠ y j → Z y + G y ≠ 0 → Solo c y

def splitThreshold (d n a b : Nat) : Nat :=
  if n = 2 then b else if n ≤ d then a+b else a + max b (a/(d-1))

theorem ordinaryList (c : Fin n) :
    ∃ l, (c::l).Nodup ∧ (∀ x, x ∈ c::l) ∧ l.length + 1 = n := by
  refine ⟨(indices n).erase c,List.nodup_cons.mpr
    ⟨(indices_nd n).not_mem_erase,(indices_nd n).erase c⟩,?_,?_⟩
  · intro x
    by_cases e : x = c
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne e).mpr (indices_mem x))
  · rw [List.length_erase_of_mem (indices_mem c),indices_len]
    have := c.isLt
    omega

variable [Laws K] {z : Int → K} {m : Int} {a b h d : Nat}

theorem threeAxes (hd : 3 ≤ d) : ∃ i j k : Fin d, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let k : Fin d := ⟨2,by omega⟩
  have ij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have ik : i ≠ k := fun h => (by decide : (0:Nat) ≠ 2) (congrArg Fin.val h)
  have jk : j ≠ k := fun h => (by decide : (1:Nat) ≠ 2) (congrArg Fin.val h)
  exact ⟨i,j,k,ij,ik,jk⟩

/-- If Z+G vanishes or is on the diagonal, Z is integral for free. -/
theorem denominatorAt {Z G : Tensor A X K} (hz : IntegerMap z) (i : A)
    (big : ∀ y, Multiple z (m^h) (G y))
    (diag : ∀ x, Z (fun _ => x) + G (fun _ => x) = 1) (y : A → X) (e : Nat)
    (check : ∀ j, y j ≠ y i → Z y + G y ≠ 0 → ∃ u : Int, z (m^e) * Z y = z u) :
    ∃ u : Int, z (m^e) * Z y = z u := by
  have integral (v : Int) (hv : Z y + G y = z v) : ∃ u : Int, z (m^e) * Z y = z u := by
    obtain ⟨s,hs⟩ := big y
    exact ⟨m^e*(v-m^h*s),by rw [hz.mul,hz.sub,← hv,← hs,addSub]⟩
  by_cases zero : Z y + G y = 0
  · exact integral 0 (zero.trans hz.zero.symm)
  by_cases same : ∀ j, y j = y i
  · exact integral 1 (by rw [show y = fun _ => y i from funext same,diag,hz.one])
  obtain ⟨j,ne⟩ := Classical.not_forall.mp same
  exact check j ne zero

theorem splitAdmissibleIff {c : X} {Z G : Tensor A X K} (hz : IntegerMap z) (i : A) :
    SplitAdmissible z m a b h c Z G ↔ SplitOnSupport z m a b h c Z G := by
  constructor
  · rintro ⟨single,other,ok⟩
    refine ⟨fun y _ _ => ⟨single y,?_⟩,ok⟩
    rintro ⟨p,q,pq,hp,hq⟩
    apply other y
    rintro ⟨r,_,only⟩
    by_cases eq : r = p
    · subst r
      exact only q (Ne.symm pq) hq
    · exact only p (Ne.symm eq) hp
  · rintro ⟨den,big,diag,supp⟩
    refine ⟨?_,?_,big,diag,supp⟩
    · intro y hy
      apply denominatorAt hz i big diag y a
      intro j ne live
      exact (den y (supp y j i ne live) ⟨j,i,ne⟩).1 hy
    · intro y hy
      apply denominatorAt hz i big diag y b
      intro j ne live
      have ok := supp y j i ne live
      apply (den y ok ⟨j,i,ne⟩).2
      obtain ⟨p,hp⟩ := ok.1
      exact Classical.byContradiction fun no => hy ⟨p,hp,fun q qp hq => no ⟨q,p,qp,hq,hp⟩⟩

end Star
