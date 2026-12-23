import JointSpec

/-! One tensor for three direction lists. In coordinates x,y,u,C the
labels are 0,1,2,3. A transposition allows any prescribed star. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat}

private inductive JointCell where
  | null | diag | diagC | fracT | fracS | negR | extra
  deriving DecidableEq

private def jointCell : Fin 4 → Fin 4 → Fin 4 → JointCell
  | 0, 0, 0 | 1, 1, 1 | 2, 2, 2 => .diag
  | 3, 3, 3 => .diagC
  | 3, 2, 1 | 0, 1, 3 => .fracT
  | 0, 3, 1 | 1, 2, 3 => .fracS
  | 1, 0, 0 | 3, 0, 0 | 2, 1, 2 | 2, 3, 2 => .negR
  | 3, 3, 1 => .extra
  | _, _, _ => .null

private def jointValue (r t s T S : K) : JointCell → K
  | .null => 0
  | .diag => 1
  | .diagC => t*s
  | .fracT => T
  | .fracS => S
  | .negR => 0-r
  | .extra => t*s-1

private def jointError (r t s : K) : JointCell → K
  | .negR => r
  | .diagC | .extra => 1-t*s
  | _ => 0

private def labelC (c i : Fin 4) : Fin 4 :=
  if i = c then 3 else if i = 3 then c else i

private theorem label_eq : ∀ c i j, labelC c i = labelC c j ↔ i = j := by decide
private theorem label_star : ∀ c i, labelC c i = 3 ↔ i = c := by decide

private def chosenCell (c : Fin 4) (w : Fin 3 → Fin 4) : JointCell :=
  jointCell (labelC c (w 0)) (labelC c (w 1)) (labelC c (w 2))

private theorem fourCases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

set_option synthInstance.maxSize 512 in
private theorem shapeJoint : ∀ i j k : Fin 4,
    (jointCell i j k = .diag ∨ jointCell i j k = .diagC →
      ∀ l b, word3 i j k l = word3 i j k b) ∧
    (jointCell i j k = .fracT ∨ jointCell i j k = .fracS →
      Solo 3 (word3 i j k) ∧ Allowed 3 (word3 i j k)) := by
  simp only [Allowed, Solo, ← Classical.not_forall_not]
  decide

private theorem legalJoint (hz : IntegerMap z) {a : Fin 3 → Nat} (full : ∀ i, a i = h)
    (c : Fin 4) (t s : Int) (div : m^h ∣ 1-t*s) {T S : K}
    (nt : z (m^h) * T = z t) (ns : z (m^h) * S = z s) :
    AxisSupport z m a h c
      (fun w => jointValue (z (m^h)) (z t) (z s) T S (chosenCell c w))
      (fun w => jointError (z (m^h)) (z t) (z s) (chosenCell c w)) := by
  have good : Multiple z (m^h) (1-z t*z s) := by
    obtain ⟨k,hk⟩ := div
    exact ⟨k,by rw [← hk,hz.sub,hz.one,hz.mul]⟩
  have neg (x y : K) : x-y + (y-x) = 0 := by rw [← cross,addC y,subS]
  refine ⟨?_,?_,?_⟩
  · intro w
    dsimp only
    cases chosenCell c w <;> first | exact good | exact ⟨1,by rw [Int.mul_one]; rfl⟩ |
      exact ⟨0,by rw [Int.mul_zero,hz.zero]; rfl⟩
  · intro x
    dsimp only [chosenCell]
    rcases fourCases (labelC c x) with e|e|e|e <;> rw [e]
    · exact addZ _
    · exact addZ _
    · exact addZ _
    · exact (addC ..).trans (subAdd ..)
  intro w i j ne live
  let v := fun l => labelC c (w l)
  obtain ⟨diag,single⟩ := shapeJoint (v 0) (v 1) (v 2)
  have eta : word3 (v 0) (v 1) (v 2) = v := by
    funext l
    have alt : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases alt with rfl|rfl|rfl <;> rfl
  rw [eta] at diag single
  have off : ¬ (chosenCell c w = .diag ∨ chosenCell c w = .diagC) :=
    fun e => ne ((label_eq _ _ _).mp (diag e i j))
  have frac : chosenCell c w = .fracT ∨ chosenCell c w = .fracS := by
    dsimp only at live
    generalize chosenCell c w = cell at off live ⊢
    cases cell <;> simp [jointValue,jointError,neg,subAdd,addZ] at off live ⊢
  obtain ⟨⟨l,star,rest⟩,ok⟩ := single frac
  have eq : w l = c := (label_star ..).mp star
  refine ⟨⟨⟨l,eq⟩,?_⟩,⟨l,eq,fun j hj e => rest j hj ((label_star ..).mpr e)⟩,?_⟩
  · intro p ep b nb const
    apply ok.2 p ((label_star ..).mpr ep) (labelC c b) (mt (label_star ..).mp nb)
    exact fun j hj => congrArg (labelC c) (const j hj)
  intro k _
  dsimp only
  rw [full k]
  rcases frac with e|e
  · exact ⟨t,by rw [e]; change _ * (T+0) = _; rwa [addZ]⟩
  · exact ⟨s,by rw [e]; change _ * (S+0) = _; rwa [addZ]⟩

/- The two separated factors are x-r(y+C) and u-r(y+C). The
remaining product is (y+tC)(y+sC)(y+C). -/
private def jointCol (r : K) (pivot i : Fin 4) : K :=
  if i = pivot then 1 else if i = 1 ∨ i = 3 then 0-r else 0

private def jointX (T S : K) : Fin 4 → Fin 4 → K
  | 0, 0 => 1
  | 3, 1 => S
  | 1, 3 => T
  | _, _ => 0

private def jointU (T S : K) : Fin 4 → Fin 4 → K
  | 2, 2 => 1
  | 3, 1 => T
  | 1, 3 => S
  | _, _ => 0

private def jointLine (t : K) : Fin 4 → K
  | 1 => 1
  | 3 => t
  | _ => 0

private theorem jointExpansion (r t s T S : K) (nt : r*T = t) (ns : r*S = s)
    (ts : t+s = 1) (i j k : Fin 4) :
    jointValue r t s T S (jointCell i j k) =
    jointCol r 0 i * jointX T S j k + (jointCol r 2 j * jointU T S i k +
      jointLine t i * (jointLine s j * jointLine (1:K) k)) := by
  have az (x : K) : 0+x = x := by rw [addC,addZ]
  have mz (x : K) : 0*x = 0 := by rw [mulC,mulZ]
  have mo (x : K) : 1*x = x := by rw [mulC,mulO]
  have neg (x y : K) : (0-x)*y = 0-x*y := by rw [mulC,distS,mulZ,mulC x]
  have nx (x : K) : x+(0-x) = 0 := by rw [addC,subAdd]
  have back : 0-s+(0-t+1) = 0 := by
    rw [← addA,← cross,addZ,addC s,ts,subAdd]
  have back2 : 0-t+(0-s+1) = 0 := by rw [← addA,← cross,addZ,ts,subAdd]
  have back' : 0-s+(0-t+t*s) = t*s-1 := by
    rw [← addA,← cross,addZ,addC s,ts,← subZ (t*s),← cross,az,addZ,subZ]
  rcases fourCases i with rfl|rfl|rfl|rfl <;>
    rcases fourCases j with rfl|rfl|rfl|rfl <;>
    rcases fourCases k with rfl|rfl|rfl|rfl <;>
    simp [jointCell,jointValue,jointCol,jointX,jointU,jointLine,az,mz,mo,neg,nt,ns,
      addZ,mulO,mulZ,subZ,subAdd,nx,back,back2,back']

/-- The root gives a single admissible array, with both prescribed lists
and also one slice per axis. Only the last product changes its direction. -/
theorem jointBuild (hz : IntegerMap z) (hm : 2 ≤ m) (c : Fin 4)
    {a : Fin 3 → Nat} (full : ∀ i, a i = h) (root : ∃ t : Int, m^h ∣ t*t-t+1) :
    ∃ Z G : JTensor K, AxisSupport z m a h c Z G ∧
      Realizes [0,0,1] Z ∧ Realizes [0,1,1] Z ∧ Realizes [0,1,2] Z := by
  obtain ⟨t,ht⟩ := root
  let s := 1-t
  let r := z (m^h)
  have div : m^h ∣ 1-t*s := by
    have e : 1-t*s = t*t-t+1 := by rw [show s = 1-t from rfl,Int.mul_sub,Int.mul_one]; omega
    rwa [e]
  obtain ⟨T,et⟩ := divide r (z t) (arPower hz hm h)
  obtain ⟨S,es⟩ := divide r (z s) (arPower hz hm h)
  have nt : r*T = z t := (mulC ..).trans et.symm
  have ns : r*S = z s := (mulC ..).trans es.symm
  have ts : z t + z s = 1 := by
    rw [← hz.add,show t+s=1 by dsimp [s]; omega,hz.one]
  let f := labelC c
  let X : Piece (Fin 3) (Fin 4) K :=
    ⟨0,jointCol r 0 ∘ f,fun w => jointX T S (f (w 1)) (f (w 2)),
      fun _ _ e => by simp only [e 1 (by decide),e 2 (by decide)]⟩
  let U : Piece (Fin 3) (Fin 4) K :=
    ⟨1,jointCol r 2 ∘ f,fun w => jointU T S (f (w 0)) (f (w 2)),
      fun _ _ e => by simp only [e 0 (by decide),e 2 (by decide)]⟩
  let A := jointLine (z t) ∘ f
  let B := jointLine (z s) ∘ f
  let C := jointLine (1:K) ∘ f
  let P : Piece (Fin 3) (Fin 4) K :=
    ⟨0,A,fun w => B (w 1) * C (w 2),
      fun _ _ e => by simp only [e 1 (by decide),e 2 (by decide)]⟩
  let Q : Piece (Fin 3) (Fin 4) K :=
    ⟨1,B,fun w => A (w 0) * C (w 2),
      fun _ _ e => by simp only [e 0 (by decide),e 2 (by decide)]⟩
  let R : Piece (Fin 3) (Fin 4) K :=
    ⟨2,C,fun w => A (w 0) * B (w 1),
      fun _ _ e => by simp only [e 0 (by decide),e 1 (by decide)]⟩
  refine ⟨_,_,legalJoint hz full c t s div nt ns,⟨[X,P,U],rfl,?_⟩,
    ⟨[X,U,Q],rfl,?_⟩,⟨[X,U,R],rfl,?_⟩⟩
  all_goals
    intro w
    rw [total,total,total,total,addZ]
    have ex := jointExpansion r _ _ _ _ nt ns ts (f (w 0)) (f (w 1)) (f (w 2))
  · rw [addC (P.value w)]
    exact ex
  · have same : Q.value w = P.value w := swap _ _ _
    rw [same]
    exact ex
  · have same : R.value w = P.value w := (mulC ..).trans (mulA ..)
    rw [same]
    exact ex

end Layer
