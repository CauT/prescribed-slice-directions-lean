import FixedSections
import ProfileCore

/-! The explicit tensor from the shared-direction example. All calculations
work over any field with an embedded copy of the integers. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int}

/- The entries are 0, 1, ±m⁻⁴, ±m², -m⁶ or -m⁸.
The three entries -m⁶ are precisely those canceled by G. -/
private inductive Cell3 where
  | null | diag | posB | negB | posP | negP | negR | negS
  deriving DecidableEq

private def grid3 : Fin 4 → Fin 4 → Fin 4 → Cell3
  | 0, 0, 0 | 1, 1, 1 | 2, 2, 2 | 3, 3, 3 => .diag
  | 1, 3, 0 | 0, 3, 1 | 1, 3, 2 => .posB
  | 3, 2, 0 | 3, 2, 1 | 0, 3, 2 | 1, 2, 3 => .negB
  | 3, 1, 0 | 3, 0, 1 | 1, 0, 3 | 0, 1, 3 => .posP
  | 2, 3, 1 => .negP
  | 2, 0, 0 | 2, 0, 2 | 2, 1, 2 => .negR
  | 2, 1, 3 => .negS
  | _, _, _ => .null

private def read3 (p r s b : K) : Cell3 → K
  | .null => 0
  | .diag => 1
  | .posB => b
  | .negB => 0-b
  | .posP => p
  | .negP => 0-p
  | .negR => 0-r
  | .negS => 0-s

private theorem four3 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

/- The support test has no scalar parameters. Kernel reduction enumerates
the 64 triples, including the equal-label single-star exclusions. -/
set_option synthInstance.maxSize 512 in
private theorem shape3 : ∀ i j k : Fin 4,
    (grid3 i j k = .diag → ∀ a b, word3 i j k a = word3 i j k b) ∧
    (grid3 i j k ≠ .diag → grid3 i j k ≠ .null → grid3 i j k ≠ .negR →
      Solo 3 (word3 i j k) ∧ Allowed 3 (word3 i j k)) := by
  simp only [Allowed, Solo, ← Classical.not_forall_not]
  decide

omit [Laws K] [Add K] [Mul K] in
private theorem visible3 (p r s b : K) :
    TwoSections (fun w => read3 p r s b (grid3 (w 0) (w 1) (w 2))) p b := by
  intro j
  rcases four3 j with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem word_eta (w : Fin 3 → Fin 4) : word3 (w 0) (w 1) (w 2) = w := by
  funext i
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl <;> rfl

private theorem legal3 (hz : IntegerMap z) {b : K} (unit : z (m^4) * b = 1) :
    Pure (A := Fin 3) z m 4 6 3
      (fun w => read3 (z (m^2)) (z (m^6)) (z (m^8)) b (grid3 (w 0) (w 1) (w 2)))
      (fun w => if grid3 (w 0) (w 1) (w 2) = .negR then z (m^6) else 0) := by
  refine ⟨?_,?_,?_⟩
  · intro w
    dsimp only
    split
    · exact ⟨1,by rw [Int.mul_one]⟩
    · exact ⟨0,by rw [Int.mul_zero,hz.zero]⟩
  · intro x
    rcases four3 x with rfl | rfl | rfl | rfl <;> exact addZ 1
  intro w i j ne live
  obtain ⟨eq,support⟩ := shape3 (w 0) (w 1) (w 2)
  rw [word_eta] at eq support
  have diag := fun e => ne (eq e i j)
  have nz : grid3 (w 0) (w 1) (w 2) ≠ .null := by
    intro e
    exact live (by simp [e,read3,addZ])
  have keep : grid3 (w 0) (w 1) (w 2) ≠ .negR := by
    intro e
    exact live (by simp [e,read3,subAdd])
  obtain ⟨one,good⟩ := support diag nz keep
  refine ⟨one,good,?_⟩
  dsimp only
  rw [if_neg keep,addZ]
  generalize grid3 (w 0) (w 1) (w 2) = cell at diag nz keep ⊢
  cases cell <;> try contradiction
  · exact ⟨1,unit.trans hz.one.symm⟩
  · exact ⟨0-1,by simp only [read3,distS,mulZ,unit,hz.sub,hz.zero,hz.one]⟩
  · exact ⟨m^4*m^2,(hz.mul ..).symm⟩
  · exact ⟨m^4*(0-m^2),by rw [hz.mul,hz.sub,hz.zero]; rfl⟩
  · exact ⟨m^4*(0-m^8),by rw [hz.mul,hz.sub,hz.zero]; rfl⟩

/- Separate X=x-ru-pC and Y=y-pC on the first axis and U=u-r(x+y)-pC
on the second. The remaining factors are tabulated by their two axes. -/
private def colX (p r : K) : Fin 4 → K
  | 0 => 1
  | 2 => 0-r
  | 3 => 0-p
  | _ => 0

private def colY (p : K) : Fin 4 → K
  | 1 => 1
  | 3 => 0-p
  | _ => 0

private def colU (p r : K) : Fin 4 → K
  | 0 | 1 => 0-r
  | 2 => 1
  | _ => 0-p

private def restX (p b : K) : Fin 4 → Fin 4 → K
  | 0, 0 => 1
  | 3, 1 => b
  | 3, 2 => 0-b
  | 1, 3 => p
  | _, _ => 0

private def restY (p b : K) : Fin 4 → Fin 4 → K
  | 1, 1 => 1
  | 3, 0 | 3, 2 => b
  | 2, 3 => 0-b
  | 0, 3 => p
  | _, _ => 0

private def restU (p b : K) : Fin 4 → Fin 4 → K
  | 3, 0 | 3, 1 => 0-b
  | 2, 2 => 1
  | 3, 3 => 0-p*b
  | _, _ => 0

/- Compare all coefficients with the three pieces. The parameter identities
are p²=q, rp=s, rb=p and qb=1, with no specialization of m. -/
private theorem expand3 (p q r s b : K) (pp : p*p = q) (rp : r*p = s)
    (rb : r*b = p) (qb : q*b = 1) (i j k : Fin 4) :
    read3 p r s b (grid3 i j k) =
       colX p r i * restX p b j k + (colY p i * restY p b j k + colU p r j * restU p b i k) := by
  have az (x : K) : 0+x = x := by rw [addC,addZ]
  have mz (x : K) : 0*x = 0 := by rw [mulC,mulZ]
  have mo (x : K) : 1*x = x := by rw [mulC,mulO]
  have neg (x y : K) : (0-x)*y = 0-x*y := by rw [mulC,distS,mulZ,mulC x]
  have neg' (x y : K) : x*(0-y) = 0-x*y := by rw [distS,mulZ]
  have nx (x : K) : x+(0-x) = 0 := by rw [addC,subAdd]
  have nn (x : K) : 0-(0-x) = x := by
    exact (congrArg (fun y => y-(0-x)) (nx x).symm).trans (addSub x (0-x))
  have rpb : r*(p*b) = q := by rw [Diagonal.swap,rb,pp]
  have ppb : p*(p*b) = 1 := by rw [← mulA,pp,qb]
  rcases four3 i with rfl | rfl | rfl | rfl <;>
    rcases four3 j with rfl | rfl | rfl | rfl <;>
    rcases four3 k with rfl | rfl | rfl | rfl <;>
    simp [grid3, read3, colX, colY, colU, restX, restY, restU, addZ, az, mulZ, mulO,
      neg, neg', nn, subZ, subAdd, nx, mo, mz, pp, rp, rb, rpb, ppb]

/-- Section 9, with no multi-star off-diagonal entries in Z + G.
The letters x, y, u, C have indices 0, 1, 2, 3. Here b = m⁻⁴. -/
theorem fixedPureWitness (hz : IntegerMap z) (hm : 2 ≤ m) :
    ∃ (Z G : Tensor (Fin 3) (Fin 4) K) (b : K),
      Pure z m 4 6 3 Z G ∧ Realizes [0,0,1] Z ∧
      TwoSections Z (z (m^2)) b ∧ z (m^4) * b = 1 := by
  have ne : z (m^4) ≠ 0 := by
    intro e
    have eq := hz.inj _ _ (e.trans hz.zero.symm)
    have := intPowerPos hm 4
    omega
  obtain ⟨b,hb⟩ := divide (z (m^4)) 1 ne
  have unit : z (m^4) * b = 1 := (mulC ..).trans hb.symm
  let p := z (m^2)
  let q := z (m^4)
  let r := z (m^6)
  let s := z (m^8)
  have powers (i j : Nat) : z (m^i) * z (m^j) = z (m^(i+j)) := by
    rw [← hz.mul,intPowerAdd]
  have rb : r*b = p := by
    have e : r = p*q := (powers 2 4).symm
    rw [e,mulA,show q*b = 1 from unit,mulO]
  let X : Piece (Fin 3) (Fin 4) K := ⟨0,colX p r,fun w => restX p b (w 1) (w 2),
    fun _ _ h => by simp only [h 1 (by decide),h 2 (by decide)]⟩
  let Y : Piece (Fin 3) (Fin 4) K := ⟨0,colY p,fun w => restY p b (w 1) (w 2),
    fun _ _ h => by simp only [h 1 (by decide),h 2 (by decide)]⟩
  let U : Piece (Fin 3) (Fin 4) K := ⟨1,colU p r,fun w => restU p b (w 0) (w 2),
    fun _ _ h => by simp only [h 0 (by decide),h 2 (by decide)]⟩
  refine ⟨_,_,b,legal3 hz unit,⟨[X,Y,U],rfl,?_⟩,visible3 p r s b,unit⟩
  intro w
  rw [total,total,total,total,addZ]
  exact expand3 p q r s b (powers 2 2) (powers 6 2) rb unit (w 0) (w 1) (w 2)

/-- The same witness also meets the general two-budget condition. -/
theorem fixedWitness (hz : IntegerMap z) (hm : 2 ≤ m) :
    ∃ (Z G : Tensor (Fin 3) (Fin 4) K) (b : K),
      SplitAdmissible z m 4 0 6 3 Z G ∧ Realizes [0,0,1] Z ∧
      TwoSections Z (z (m^2)) b ∧ z (m^4) * b = 1 := by
  obtain ⟨Z,G,b,ok,rest⟩ := fixedPureWitness hz hm
  exact ⟨Z,G,b,(splitAdmissibleIff hz (0 : Fin 3)).mpr
    ((pure_iff hz (by decide : 3 ≤ 3)).mpr ok).1,rest⟩

end Layer
