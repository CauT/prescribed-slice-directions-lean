import LayerOwner
import AxisExample
import AxisSpare
import AxisCorner

/-! A full classification for pure single stars with an independent cap on
each axis. The list fixes every slice direction, including multiplicities.
The tensor witnessing existence is allowed to vary with this list. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat}

variable {a : Fin d → Nat} {c : Fin n} {slots other : List (Fin d)}

/-- Convert the A/B arithmetic tests to signed row exponents. -/
theorem axisSpareBuild (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 3 ≤ d)
    {labels : List (Fin n)} {o : Fin n → Fin d} (ln : (c::labels).Nodup)
    (dif : ∃ i ∈ labels.map o, ∃ j ∈ labels.map o, i ≠ j)
    (spare : AxisSpare a h (labels.map o)) :
    Pure.Sound z m a h c o := by
  obtain ⟨S,nd,_,sub,lt,cost⟩ := spare
  obtain ⟨x,xc,place⟩ := Pure.chooseRows ln o
  obtain ⟨i,j,k,ij,ik,jk⟩ := threeAxes hd
  rw [List.length_map] at lt
  refine Pure.buildSpare hz hm (twoOthers i j k ij ik jk) ln dif nd lt ?_
    (fun u hu => xc u (sub u hu)) (fun u hu => place u (sub u hu))
  have val := Pure.signedTotal (S:=S) h a (fun i => (h:Int)-a i) (fun _ _ => rfl)
  rcases cost with ⟨_,pay⟩ | ⟨len,w,miss,pay⟩
  · rw [Nat.succ_mul] at pay
    exact .inl (by omega)
  exact .inr ⟨by omega,w,miss,Pure.cornerSet nd miss len (fun _ => graphLength),by omega⟩

theorem realizeAxis (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 3 ≤ d)
    (c : Fin n) (len : slots.length = n-1) (yes : AxisPattern a h slots) :
    ∃ Z G : Tensor (Fin d) (Fin n) K, AxisSupport z m a h c Z G ∧ Realizes slots Z := by
  obtain ⟨labels,o,ln,all,rfl⟩ := chooseOwner hd c len
  have work : Pure.Sound z m a h c o := by
    rcases yes with ⟨dif,spare|corner⟩
    · exact axisSpareBuild hz hm hd ln dif spare
    · exact Pure.buildCorner hz hm hd ln corner
  obtain ⟨R,span⟩ := work
  exact Pure.finishBuild hz labels ln all ⟨0,by omega⟩ span

theorem axisDirections (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : 2 ≤ n) (a : Fin d → Nat) (c : Fin n)
    (len : slots.length = n-1) :
    (∃ Z G : Tensor (Fin d) (Fin n) K, AxisSupport z m a h c Z G ∧
      Realizes slots Z ∧ Minimum (n-1) Z) ↔ AxisPattern a h slots := by
  constructor
  · rintro ⟨Z,G,ok,real,_⟩
    exact axisNecessary hz hm hh hd hn len ok real
  · intro fit
    obtain ⟨Z,G,ok,real⟩ := realizeAxis hz hm hd c len fit
    exact ⟨Z,G,ok,real,len ▸ real.uses,profileLower hz hm hh hd (axisSupported ok)⟩

/-- Prescribed directions with the numerical table of the manuscript. -/
theorem axisClassification (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : 2 ≤ n) (a : Fin d → Nat) (c : Fin n)
    (len : slots.length = n-1) :
    (∃ Z G : Tensor (Fin d) (Fin n) K, AxisSupport z m a h c Z G ∧
      Realizes slots Z ∧ Minimum (n-1) Z) ↔ AxisTable n a h slots :=
  (axisDirections hz hm hh hd hn a c len).trans (axisTable_iff hd len)

theorem AxisPattern.reassign (same : ∀ i, i ∈ slots ↔ i ∈ other)
    (len : slots.length = other.length) (fit : AxisPattern a h slots) :
    AxisPattern a h other := by
  obtain ⟨⟨i,hi,j,hj,ne⟩,case⟩ := fit
  refine ⟨⟨i,(same i).mp hi,j,(same j).mp hj,ne⟩,?_⟩
  rcases case with ⟨S,nd,sn,sub,lt,cost⟩|⟨nd,size,w,out,case⟩
  · exact .inl ⟨S,nd,sn,fun k hk => (same k).mp (sub k hk),by omega,cost⟩
  have nd' := axisFullNodup nd len (fun k => (same k).mp)
  refine .inr ⟨nd',by omega,w,fun e => out ((same w).mpr e),?_⟩
  rw [← len]
  rcases case with pay|⟨four,k,hk,S,perm,info⟩
  · exact .inl pay
  exact .inr ⟨four,k,(same k).mp hk,S,perm.trans (Tabulate.permExt slots other nd nd' same),info⟩

theorem axisRedistribute (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : 2 ≤ n) (a : Fin d → Nat) (c : Fin n)
    (len : slots.length = n-1) (len' : other.length = n-1)
    (same : ∀ i, i ∈ slots ↔ i ∈ other) :
    (∃ Z G : Tensor (Fin d) (Fin n) K, AxisSupport z m a h c Z G ∧
      Realizes slots Z ∧ Minimum (n-1) Z) ↔
    (∃ Z G : Tensor (Fin d) (Fin n) K, AxisSupport z m a h c Z G ∧
      Realizes other Z ∧ Minimum (n-1) Z) := by
  rw [axisDirections hz hm hh hd hn a c len,axisDirections hz hm hh hd hn a c len']
  exact ⟨AxisPattern.reassign same (len.trans len'.symm),
    AxisPattern.reassign (fun i => (same i).symm) (len'.trans len.symm)⟩

/-- Universal lower bound and attainment for the same precision and budgets. -/
theorem axisMinimum (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : 2 ≤ n) (a : Fin d → Nat) (c : Fin n) :
    let r := if h ≤ axisThreshold n a then n-1 else n
    (∀ Z G : Tensor (Fin d) (Fin n) K, AxisSupport z m a h c Z G →
      ∀ k, Uses k Z → r ≤ k) ∧
    ∃ Z G : Tensor (Fin d) (Fin n) K, AxisSupport z m a h c Z G ∧ Minimum r Z := by
  obtain ⟨Z,G,mul,diag,off⟩ := diagonalPair hz hd n m h
  exact minimumByDirections hd (R:=AxisSupport z m a h c)
    ⟨Z,G,mul,diag,fun y i j ne nz => False.elim (off y i j ne nz)⟩
    (fun _ _ ok => profileLower hz hm hh hd (axisSupported ok))
    (fun _ => axisDirections hz hm hh hd hn a c) (axisFree hd hn hh)

/-- The fourth denominator cap has an exact cutoff even with all three
directions fixed. The caps on the active axes are 1, 1, 0. -/
theorem axisFourExample (hz : IntegerMap z) (hm : 2 ≤ m) (c : Fin 4) (v : Nat) :
    (∃ Z G : Tensor (Fin 4) (Fin 4) K, AxisSupport z m (cornerCaps v) 5 c Z G ∧
      Realizes [0,1,2] Z ∧ Minimum 3 Z) ↔ 14 ≤ v :=
  (axisDirections hz hm (h:=5) (d:=4) (by decide) (by decide) (by decide)
    (cornerCaps v) c (slots:=[0,1,2]) rfl).trans (axisCornerFour v)

end Layer
