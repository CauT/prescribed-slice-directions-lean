import LayerSpec

/-! Restoring a single forbidden word destroys eventual full rank. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star
open scoped Classical
variable {A X K : Type} {n d : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]

/-- One slice for each distinct row, even when several labels share it. -/
private theorem groupedRows [DecidableEq X] (i : A) (q : X → X) (g : X → Tensor A X K)
    (away : ∀ a, Away i (g a)) (l : List X) (nd : l.Nodup) :
    let Z := fun y => if q (y i) ∈ l then g (q (y i)) y else 0
    Realizes (List.replicate l.length i) Z ∧ Uses l.length Z := by
  induction l with
  | nil =>
    exact ⟨⟨[], rfl, fun _ => rfl⟩, .nil⟩
  | cons a l ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨⟨bs,slots,rep⟩,uses⟩ := ih tail
    let f := fun b => if b = a then (1:K) else 0
    let p : Piece A X K := ⟨i,fun b => f (q b),g a,away a⟩
    let T : Tensor A X K := fun y => if q (y i) ∈ l then g (q (y i)) y else 0
    have step : (fun y => if q (y i) ∈ a::l then g (q (y i)) y else 0) =
        fun y => f (q (y i)) * g a y + T y := by
      funext y
      by_cases h : q (y i) = a
      · simp [T,f,h,out,mulC (1:K),mulO,addZ]
      · simp [T,f,h,mulC (0:K),mulZ,addC (0:K),addZ]
    rw [step,List.length_cons]
    exact ⟨⟨p::bs, by rw [List.map_cons,slots,List.replicate_succ],
      fun y => congrArg (fun v => p.value y + v) (rep y)⟩,
      .cons i (fun b => f (q b)) _ (away a) uses⟩

/-- Merge the star row with row t on axis i. A single zero-error witness
works at every precision and for every choice of denominator exponents. -/
theorem maximalSupport {z : Int → K} (hz : IntegerMap z)
    (hd : 3 ≤ d) (i : Fin d) {c t : Fin n} (tc : t ≠ c) :
    ∃ Z : Tensor (Fin d) (Fin n) K,
      Realizes (List.replicate (n-1) i) Z ∧ Minimum (n-1) Z ∧
      (∀ y, Z y = if (∀ j, y j = y i) ∨
        (y i = c ∧ ∀ j, j ≠ i → y j = t) ∨ (y i = t ∧ ∀ j, j ≠ i → y j = c)
        then 1 else 0) ∧
      ∀ (m : Int) (h : Nat) (B : Budget (Fin d)),
        (∀ y, Multiple z (m^h) ((fun _ : Fin d → Fin n => (0:K)) y)) ∧
        (∀ x, Z (fun _ => x) + 0 = 1) ∧
        ∀ y, ∀ j k, y j ≠ y k → Z y + 0 ≠ 0 →
          (Allowed c y ∨ (y i = c ∧ ∀ j, j ≠ i → y j = t)) ∧
          ∃ a : Int, z (m ^ B (fun j => y j ≠ c)) * (Z y + 0) = z a := by
  obtain ⟨l,nd,all,len⟩ := ordinaryList c
  obtain ⟨out,nl⟩ := List.nodup_cons.mp nd
  let flat := fun (y : Fin d → Fin n) a => ∀ j, j ≠ i → y j = a
  let q := fun a => if a = c then t else a
  let g := fun a y => if flat y a ∨ (a = t ∧ flat y c) then (1:K) else 0
  let Z := fun y : Fin d → Fin n =>
    if (∀ j, y j = y i) ∨ (y i = c ∧ flat y t) ∨ (y i = t ∧ flat y c) then (1:K) else 0
  have away (a) : Away i (g a) := by
    intro y w eq
    have h (v) : flat y v ↔ flat w v :=
      ⟨fun hy j ji => (eq j ji).symm.trans (hy j ji),
       fun hw j ji => (eq j ji).trans (hw j ji)⟩
    simp only [g,h]
  have rowsEq : Z = fun y => if q (y i) ∈ l then g (q (y i)) y else 0 := by
    funext y
    have mem : q (y i) ∈ l := (List.mem_cons.mp (all (q (y i)))).resolve_left
      (by dsimp [q]; split <;> assumption)
    have same : (∀ j, y j = y i) ↔ flat y (y i) :=
      ⟨fun h j _ => h j,fun h j => if e : j = i then congrArg y e else h j e⟩
    rw [if_pos mem]
    simp only [Z,same]
    by_cases e : y i = c
    · simp [e,q,g,Ne.symm tc,or_comm]
    · simp [e,q,g]
  have upper := groupedRows i q g away l nl
  rw [← rowsEq, show l.length = n-1 by omega] at upper
  obtain ⟨a,b,e,ab,ae,be⟩ := threeAxes hd
  have third := twoOthers a b e ab ae be
  have second (j : Fin d) : ∃ k, k ≠ j := by
    obtain ⟨k,h,_⟩ := third j j
    exact ⟨k,h⟩
  have diag (x) : Z (fun _ => x) = 1 := if_pos (.inl (fun _ => rfl))
  refine ⟨Z,upper.1,⟨upper.2,?_⟩,fun _ => rfl,?_⟩
  · intro k u
    rw [show n-1 = l.length by omega]
    apply exactLower u second l nl (fun x _ => diag x)
    intro y mem j k ne
    have ord (p) : y p ≠ c := fun eq => out (eq ▸ mem p)
    apply if_neg
    rintro (h|⟨h,_⟩|⟨_,h⟩)
    · exact ne ((h j).trans (h k).symm)
    · exact ord i h
    · obtain ⟨p,pi⟩ := second i
      exact ord p (h p pi)
  intro m h B
  refine ⟨fun _ => ⟨0,by rw [Int.mul_zero,hz.zero]⟩,fun x => ?_,?_⟩
  · rw [addZ,diag]
  intro y j k ne nz
  rw [addZ] at nz ⊢
  simp only [Z] at nz ⊢
  split
  · rename_i hit
    refine ⟨?_,_,mulO _⟩
    rcases hit with same | restored | ⟨_,rev⟩
    · exact False.elim (ne ((same j).trans (same k).symm))
    · exact .inr restored
    obtain ⟨p,pi⟩ := second i
    refine .inl ⟨⟨p,rev p pi⟩,?_⟩
    intro u _ v vc lone
    obtain ⟨w,wi,wu⟩ := third i u
    exact vc ((lone w wu).symm.trans (rev w wi))
  · rename_i miss
    exact False.elim (nz (if_neg miss))

end Layer
