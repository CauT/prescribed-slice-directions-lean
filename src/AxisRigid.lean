import AxisWitness
import AxisContract

/-! The same sparse tensor admits exactly the optimal lists containing
both marked axes. A missing direction would leave a diagonal of rank n
after summing over all letters except A and applying two row operations. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {K : Type} {d n h e : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {A B C : Fin n} {j k : Fin d} {slots : List (Fin d)}

private noncomputable def tailBit {I : Type} (K : Type) [OfNat K 0] [OfNat K 1]
    (i : I) (x : Fin n) (w : I → Fin n) : K := if ∀ t, t ≠ i → w t = x then 1 else 0

private theorem tracePoint (jk : j ≠ k) (L : List (Fin n)) (nd : L.Nodup)
    (mem : ∀ t, t ∈ L ↔ t ≠ A) (v : Fin d → Fin n) (x : Fin n)
    (same : ∀ i, i ≠ j → i ≠ k → v i = x) (r : K) (w : {i // i ≠ j} → Fin n) :
    let u : {i // i ≠ j} := ⟨k,jk.symm⟩
    total (fun t => r * alphabetPoint K v (omitWord j w t)) L =
      if v j = A then 0 else if w u = v k then r * tailBit K u x w else 0 := by
  let u : {i // i ≠ j} := ⟨k,jk.symm⟩
  have hit (t) : omitWord j w t = v ↔
      t = v j ∧ w u = v k ∧ ∀ i, i ≠ u → w i = x := by
    constructor
    · intro eq
      refine ⟨by simpa [omitWord] using congrFun eq j,
        by simpa [omitWord,jk.symm,u] using congrFun eq k,?_⟩
      intro i ne
      have ik : i.val ≠ k := fun f => ne (Subtype.ext f)
      simpa [omitWord,i.property,same i i.property ik] using congrFun eq i
    · rintro ⟨rfl,wk,rest⟩
      funext i
      by_cases ij : i = j
      · simp [omitWord,ij]
      rw [omitWord,dif_neg ij]
      by_cases ik : i = k
      · subst i; exact wk
      exact (rest ⟨i,ij⟩ (fun f => ik (congrArg Subtype.val f))).trans (same i ij ik).symm
  dsimp only
  by_cases va : v j = A
  · rw [if_pos va]
    have out : v j ∉ L := fun hv => (mem _).mp hv va
    clear mem nd
    induction L with
    | nil => rfl
    | cons t L ih =>
      have eq : t ≠ v j := fun f => out (by simp [f])
      rw [total,ih (fun h => out (List.mem_cons_of_mem _ h)),addZ,alphabetPoint,
        if_neg (fun e => eq ((hit t).mp e).1),mulZ]
  rw [if_neg va,uniqueSum _ nd _ ((mem _).mpr va) _ (fun t ne =>
    by simp [alphabetPoint,hit,ne,mulZ])]
  by_cases wk : w u = v k <;> simp only [alphabetPoint,hit,true_and,wk,tailBit,mulZ,if_true,if_false,false_and,u] at *

/-- If j is absent, summing over the letters other than B on j leaves
a triangular perturbation of a weighted diagonal. One shear on k clears it.
This test is independent of all coefficients on the excluded face. -/
theorem axisForcedSlot {Z : Tensor (Fin d) (Fin n) K} {R S : K}
    (hd : 3 ≤ d) (jk : j ≠ k) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) (nz : R ≠ 0)
    (spec : ∀ v, v j ≠ B → Z v = alphabetPoint K (fun _ => v k) v -
      (R * alphabetPoint K (put (fun _ => B) j A) v +
       S * alphabetPoint K (put (fun _ => C) k A) v))
    (real : Realizes slots Z) (small : slots.length < n) : j ∈ slots := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨L,nd,all,_⟩ := ordinaryList B
  obtain ⟨out,nl⟩ := List.nodup_cons.mp nd
  have mem t : t ∈ L ↔ t ≠ B :=
    ⟨fun h eq => out (eq ▸ h),fun ne => (List.mem_cons.mp (all t)).resolve_left ne⟩
  let u : {i // i ≠ j} := ⟨k,jk.symm⟩
  let U := omitSum j L Z
  have val (w : {i // i ≠ j} → Fin n) : U w =
      (if w u = B then 0 else tailBit K u (w u) w) -
      ((if w u = B then R * tailBit K u B w else 0) +
       (if w u = A then S * tailBit K u C w else 0)) := by
    let v := omitWord j w
    have form (a) (ha : a ∈ L) : Z (v a) =
        1 * alphabetPoint K (fun _ => w u) (v a) -
        (R * alphabetPoint K (put (fun _ => B) j A) (v a) +
         S * alphabetPoint K (put (fun _ => C) k A) (v a)) := by
      rw [spec _ (by simpa [v,omitWord] using (mem a).mp ha),
          show v a k = w u from dif_neg jk.symm,mulC (1:K),mulO]
    have congr (l : List (Fin n)) (f g : Fin n → K) (same : ∀ i ∈ l, f i = g i) :
        total f l = total g l := by
      induction l with
      | nil => rfl
      | cons i l ih => rw [total,total,same _ (by simp),ih (fun i hi => same i (by simp [hi]))]
    dsimp only [U,omitSum]
    rw [congr L _ _ form,totalSub,total_add]
    rw [tracePoint jk L nl mem _ (w u) (fun _ _ _ => rfl),
        tracePoint jk L nl mem (put (fun _ => B) j A) B (fun _ ij _ => if_neg ij) R w,
        tracePoint jk L nl mem (put (fun _ => C) k A) C (fun _ _ ik => if_neg ik) S w]
    simp only [put,if_true,if_neg jk,if_neg jk.symm,if_neg ab,if_neg bc.symm,
      u,mulC (1:K),mulO]
  let f := fun x => if x = A then 0-S else 0
  let D := shear u C f U
  have diagonal (w) : D w =
      (if w u = B then 0-R else 1) * tailBit K u (w u) w := by
    have shift : tailBit K u C (put w u C) = tailBit K u C w := by
      have eq : (∀ i, i ≠ u → put w u C i = C) ↔ (∀ i, i ≠ u → w i = C) := by
        constructor <;> intro b i hi <;> simpa only [put,if_neg hi] using b i hi
      simp only [tailBit,eq]
    have clean : U (put w u C) = tailBit K u C w := by
      rw [val,show put w u C u = C from if_pos rfl,if_neg bc.symm,if_neg bc.symm,
        if_neg ac.symm,shift,addZ,subZ]
    dsimp only [D,shear]
    rw [val,clean]
    by_cases a : w u = A
    · have cancel (x y : K) : x-y-(0-y) = x := by
        have step : x-y = x+(0-y) := by simpa only [addZ,addC (0:K),subZ] using cross x 0 0 y
        rw [step,addSub]
      rw [a,if_neg ab,if_neg ab,if_pos rfl,addC (0:K),addZ,show f A = 0-S from if_pos rfl,
          mulC (0-S),distS,mulZ,mulC _ S,cancel,if_neg ab,mulC (1:K),mulO]
    rw [if_neg a,addZ,show f (w u) = 0 from if_neg a,mulC (0:K),mulZ,subZ]
    by_cases b : w u = B
    · rw [b,if_pos rfl,if_pos rfl,if_pos rfl,mulC (0-R),distS,mulZ,mulC]
    · rw [if_neg b,if_neg b,if_neg b,subZ,mulC (1:K),mulO]
  have axes (i : {t // t ≠ j}) : ∃ r, r ≠ i := by
    obtain ⟨x,y,z,xy,xz,yz⟩ := threeAxes hd
    obtain ⟨r,rj,ri⟩ := twoOthers x y z xy xz yz j i.val
    exact ⟨⟨r,rj⟩,fun eq => ri (congrArg Subtype.val eq)⟩
  have lower := diagonalMinimum (T:=D) u axes (indices n) (indices_nd _) (by
    intro x
    rw [diagonal,tailBit,if_pos (show ∀ i, i ≠ u → x = x from fun _ _ => rfl),mulO]
    refine iff_of_true ?_ (indices_mem _)
    split
    · intro eq
      apply nz
      rw [← peel (0:K) R,eq,subS]
    exact Laws.ne) (by
    intro w i l ne
    have diff : ¬ ∀ t, t ≠ u → w t = w u := by
      intro eq
      have same t : w t = w u := if h : t = u then congrArg w h else eq t h
      exact ne ((same i).trans (same l).symm)
    rw [diagonal,tailBit,if_neg diff,mulZ])
  have len := lower.2 _ ((real.omitSum miss L).shear u C f)
  rw [indices_len] at len
  omega

/-- Every short list for this fixed tensor must use both marked axes,
even before imposing the error divisibility or any denominator cap. -/
theorem axisFixedForced (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 3 ≤ d)
    (jk : j ≠ k) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (real : Realizes slots (axisFixedZ z m h e j k A B C)) (small : slots.length < n) :
    j ∈ slots ∧ k ∈ slots := by
  constructor
  · apply axisForcedSlot hd jk ab ac bc (arPower hz hm h) (S:=z (m^(e-h))) _ real small
    intro v ne
    have diff : v ≠ axisMarked j k A B C := fun eq =>
      ne (by rw [eq]; simp [axisMarked,jk])
    rw [axisFixedZ,axisFixedM,axisFixedG,show alphabetPoint K (axisMarked j k A B C) v = 0
      from if_neg diff,mulZ,subZ]
  apply axisForcedSlot hd jk.symm ac ab bc.symm (arPower hz hm (e-h)) (S:=z (m^h)) _ real small
  intro v ne
  have diff : v ≠ axisMarked j k A B C := fun eq => ne (by rw [eq]; exact if_pos rfl)
  have diag : alphabetPoint K (fun _ => v k) v = alphabetPoint K (fun _ => v j) v := by
    by_cases eq : v k = v j
    · rw [eq]
    rw [alphabetPoint,alphabetPoint,if_neg (fun same => eq (congrFun same j).symm),
        if_neg (fun same => eq (congrFun same k))]
  rw [axisFixedZ,axisFixedM,axisFixedG,show alphabetPoint K (axisMarked j k A B C) v = 0
    from if_neg diff,mulZ,subZ,diag,addC]

/-- All optimal direction lists of one and the same Z. -/
theorem axisFixedDirections (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 3 ≤ d) (he : 2*h ≤ e)
    (jk : j ≠ k) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) (len : slots.length = n-1) :
    Realizes slots (axisFixedZ z m h e j k A B C) ↔ j ∈ slots ∧ k ∈ slots :=
  ⟨fun r => axisFixedForced hz hm hd jk ab ac bc r (by have := A.isLt; omega),
   fun t => (axisFixedSlices hz hm he jk ab ac bc len t.1 t.2).1⟩

end Layer
