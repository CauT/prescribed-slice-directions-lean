import FixedKernel

/-! An order-four example with a common M. Six off-diagonal sections force
two first-axis slices if only the first two directions are available. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star
open scoped Classical
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]

def word4 (i j k l : Fin 4) (a : Fin 4) : Fin 4 :=
  if a = 0 then i else if a = 1 then j else if a = 2 then k else l

/-- The six rectangular matrix units occur after restricting the first
two axes to two and three labels, respectively. -/
def SixSections (Z : Tensor (Fin 4) (Fin 4) K) (d : K) : Prop :=
  ∀ t ∈ ([0,1,2] : List (Fin 4)), ∀ a ∈ ([0,1] : List (Fin 4)),
    ∃ k l, ∀ i ∈ ([0,1] : List (Fin 4)), ∀ j ∈ ([0,1,2] : List (Fin 4)),
      Z (word4 i j k l) = if i = a ∧ j = t then d else 0

private theorem fourCancel {x y : K} (hx : x ≠ 0) (e : x*y = 0) : y = 0 := by
  obtain ⟨u,hu⟩ := divide x 1 hx
  rw [← mulO y,hu,swap,mulC y x,e,mulZ]

/-- Killing the two slices on axis 1 would put all the contracted columns
on the same line. Two of the six sections give independent columns. -/
theorem fourObstruction {Z : Tensor (Fin 4) (Fin 4) K} {d : K}
    (nd : d ≠ 0) (sections : SixSections Z d) : ¬ Realizes [0,1,1] Z := by
  intro real
  obtain ⟨f,g,r,R,images⟩ := commonLine (by decide) real
  obtain ⟨v,kill,t,ht,nt⟩ := nonzeroPerp (0 : Fin 4) [1,2] (by decide) [g,r] rfl
  let col (i k l) := total (fun j => v j * Z (word4 i j k l)) [0,1,2]
  have line (k l) : ∃ b, ∀ i, col i k l = f i * b :=
    ⟨_,fun i => images [0,1,2] v (kill g (by simp)) (kill r (by simp)) i
      (fun a => if a = 2 then k else l)⟩
  have eq (a : Fin 4) (ha : a ∈ [0,1]) :
      ∃ b, ∀ i ∈ ([0,1] : List (Fin 4)), f i * b = if i = a then v t * d else 0 := by
    obtain ⟨k,l,hkl⟩ := sections t ht a ha
    obtain ⟨b,hb⟩ := line k l
    refine ⟨b,?_⟩
    intro i hi
    rw [← hb]
    have za (x : K) : 0 + x = x := by rw [addC,addZ]
    dsimp only [col]
    rw [total,total,total,total,hkl i hi 0 (by decide),hkl i hi 1 (by decide),
      hkl i hi 2 (by decide)]
    simp at ht
    rcases ht with rfl|rfl|rfl <;> by_cases e : i = a <;> simp (config := {decide := true}) [e,mulZ,addZ,za]
  obtain ⟨b,hb⟩ := eq 0 (by decide)
  obtain ⟨c,hc⟩ := eq 1 (by decide)
  have nz : v t * d ≠ 0 := fun h => nd (fourCancel nt h)
  have first : f 0 ≠ 0 := by
    intro e
    apply nz
    rw [← (hb 0 (by decide)).trans (if_pos rfl),e,mulC,mulZ]
  have cc : c = 0 := fourCancel first
    ((hc 0 (by decide)).trans (if_neg (by decide)))
  exact nz (by rw [← (hc 1 (by decide)).trans (if_pos rfl), cc,mulZ])

private def fourAt (a i : Fin 4) : K := if i = a then 1 else 0
private def fourU (q : K) (i : Fin 4) :=
  if i = 0 then 1 else if i = 3 then q else 0

private abbrev fourTriple (x i j k : Fin 4) := i = x ∧ j = x ∧ k = x

private def fourR (b : K) (j k l : Fin 4) :=
  if fourTriple 0 j k l then 1 else if fourTriple 3 j k l then b else 0

private def fourRest (x i j k : Fin 4) : K :=
  if fourTriple x i j k then 1 else 0

private def fourBase (q b : K) (w : Fin 4 → Fin 4) : K :=
  fourU q (w 0) * fourR b (w 1) (w 2) (w 3) +
  (fourAt 1 (w 0) * fourRest 1 (w 1) (w 2) (w 3) +
   fourAt 2 (w 1) * fourRest 2 (w 0) (w 2) (w 3))

private def fourNoise (q : K) (w : Fin 4 → Fin 4) :=
  if w 0 = 3 ∧ fourTriple 0 (w 1) (w 2) (w 3) then 0 - q else 0

private def fourTarget (b : K) (w : Fin 4 → Fin 4) :=
  if fourTriple (w 0) (w 1) (w 2) (w 3) then 1
  else if w 0 = 0 ∧ fourTriple 3 (w 1) (w 2) (w 3) then b else 0

private theorem fourZadd (x : K) : 0 + x = x := by rw [addC,addZ]
private theorem fourZmul (x : K) : 0 * x = 0 := by rw [mulC,mulZ]
private theorem fourOmul (x : K) : 1 * x = x := by rw [mulC,mulO]

private theorem fourBaseEq {q b : K} (inv : q * b = 1) (w : Fin 4 → Fin 4) :
    fourBase q b w + fourNoise q w = fourTarget b w := by
  have cases4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases cases4 (w 0) with e|e|e|e
  · simp (config := {decide := true}) [fourBase,fourNoise,fourTarget,fourTriple,
      fourU,fourR,fourRest,fourAt,e,fourZmul,addZ,mulZ,fourOmul]
  · simp (config := {decide := true}) [fourBase,fourNoise,fourTarget,fourTriple,
      fourU,fourR,fourRest,fourAt,e,fourZmul,addZ,mulZ,fourOmul,fourZadd]
  · by_cases h : w 1 = 2 <;> simp (config := {decide := true})
      [fourBase,fourNoise,fourTarget,fourTriple,fourU,fourRest,fourAt,e,h,
        fourZmul,addZ,mulZ,fourOmul,fourZadd]
  · by_cases h : fourTriple 0 (w 1) (w 2) (w 3)
    · obtain ⟨h1,h2,h3⟩ := h
      simp (config := {decide := true}) [fourBase,fourNoise,fourTarget,fourTriple,
        fourU,fourR,fourRest,fourAt,e,h1,h2,h3,fourZmul,addZ,mulZ,mulO,
        show q + (0-q) = 0 from (addC q (0-q)).trans (subAdd _ _)]
    · have off : fourRest (K:=K) 2 3 (w 2) (w 3) = 0 :=
        if_neg (fun p => absurd p.1 (by decide))
      simp (config := {decide := true}) [fourBase,off,fourNoise,fourTarget,
        fourU,fourR,fourAt,e,h,fourZmul,addZ,mulZ,inv]
      split <;> simp [inv,mulZ]

variable {z : Int → K} {m : Int} {h : Nat} {B : Budget (Fin 4)}

private theorem fourValid (hz : IntegerMap z) (enough : h ≤ B (· = 0))
    {b : K} (inv : z (m^h) * b = 1)
    {Z G : Tensor (Fin 4) (Fin 4) K}
    (same : ∀ w, Z w + G w = fourTarget b w)
    (err : ∀ w, Multiple z (m^h) (G w)) : Valid z m B h 3 Z G := by
  have full (w : Fin 4 → Fin 4) (h : fourTriple (w 0) (w 1) (w 2) (w 3)) :
      ∀ i, w i = w 0 := by
    intro i
    have cases4 : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
    rcases cases4 i with rfl|rfl|rfl|rfl
    · rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  refine ⟨?_,err,fun x => (same _).trans (if_pos ⟨rfl,rfl,rfl⟩),?_⟩
  · intro w
    let d : Int := m ^ B (fun i => w i ≠ 3)
    have grid : ∃ k, z d * (Z w + G w) = z k := by
      rw [same]
      unfold fourTarget
      split
      · exact ⟨d, mulO _⟩
      split
      · next pos =>
        have val : (fun i => w i ≠ 3) = (fun i => i = 0) := by
          funext i
          have cases4 : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
          rcases cases4 i with rfl|rfl|rfl|rfl <;>
            simp (config := {decide := true}) [pos.1,pos.2.1,pos.2.2.1,pos.2.2.2]
        obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le enough
        have hd : d = m^j * m^h := by
          dsimp only [d]
          rw [val,hj,Nat.add_comm,intPowerAdd]
        exact ⟨m^j,by rw [hd,hz.mul,mulA,inv,mulO]⟩
      · exact ⟨0,by rw [mulZ,hz.zero]⟩
    obtain ⟨k,hk⟩ := grid
    obtain ⟨l,hl⟩ := err w
    rw [dist] at hk
    exact ⟨k-d*(m^h*l),by rw [hz.sub,hz.mul,← hl,← hk,addSub]⟩
  · intro w i j ne nz
    rw [same] at nz
    unfold fourTarget at nz
    split at nz
    · next yes => exact absurd ((full _ yes i).trans (full _ yes j).symm) ne
    split at nz
    · next pos =>
      refine ⟨⟨1,pos.2.1⟩,?_⟩
      intro k _ t diff bad
      by_cases e : k = 1
      · exact diff ((bad 2 (by rw [e]; decide)).symm.trans pos.2.2.1)
      · exact diff ((bad 1 (Ne.symm e)).symm.trans pos.2.1)
    · exact absurd rfl nz

-- A routing of the two by three rectangle to the six ordered distinct
-- pairs of ordinary labels in the last two slots.
private def fourTag (a t : Fin 4) : Fin 4 × Fin 4 :=
  if a = 0 then (if t = 0 then (0,1) else if t = 1 then (0,2) else (1,0))
  else (if t = 0 then (1,2) else if t = 1 then (2,0) else (2,1))

private def fourPacket (q : K) (a j k l : Fin 4) :=
  if j ≠ 3 ∧ (k,l) = fourTag a j then q else 0

private def fourMove (q : K) (w : Fin 4 → Fin 4) :=
  fourU q (w 0) * fourPacket q 0 (w 1) (w 2) (w 3) +
  fourAt 1 (w 0) * fourPacket q 1 (w 1) (w 2) (w 3)

private theorem fourMoveDiv (hz : IntegerMap z) {n : Int} (hn : 2 ≤ n) (w) :
    Multiple z n (fourMove (z n) w) := by
  have ev := multipleNoise hz hn
  have packet (a) : Multiple z n (fourPacket (z n) a (w 1) (w 2) (w 3)) := by
    unfold fourPacket
    split
    · exact ⟨1,by rw [Int.mul_one]⟩
    · exact ev.zero
  apply ev.add
  · unfold fourU
    split
    · exact safeOne _ _ (packet 0)
    split
    · exact safeInt hz n n _ (packet 0)
    · rw [fourZmul]; exact ev.zero
  · unfold fourAt
    split
    · exact safeOne _ _ (packet 1)
    · rw [fourZmul]; exact ev.zero

private theorem fourUnits (q b : K) :
    SixSections (fun w => fourBase q b w + fourMove q w) q := by
  intro t ht a ha
  let k := (fourTag a t).1
  let l := (fourTag a t).2
  have diff : k ≠ l := (show ∀ i j, (fourTag i j).1 ≠ (fourTag i j).2 by decide) a t
  have uniq : ∀ a ∈ ([0,1] : List (Fin 4)), ∀ t ∈ ([0,1,2] : List (Fin 4)),
      ∀ i ∈ ([0,1] : List (Fin 4)), ∀ j ∈ ([0,1,2] : List (Fin 4)),
        (j ≠ 3 ∧ fourTag a t = fourTag i j) ↔ (i = a ∧ j = t) := by decide
  refine ⟨k,l,?_⟩
  intro i hi j hj
  have blank (x s) : ¬ fourTriple x s k l := fun h => diff (h.2.1.trans h.2.2.symm)
  have pack (n) (hn : n ∈ [0,1]) : fourPacket q n j k l =
      if n = a ∧ j = t then q else 0 := by
    unfold fourPacket
    simp only [show (k,l) = fourTag a t from rfl, uniq a ha t ht n hn j hj]
  change (fourU q i * fourR b j k l +
    (fourAt 1 i * fourRest 1 j k l + fourAt 2 j * fourRest 2 i k l)) +
    (fourU q i * fourPacket q 0 j k l + fourAt 1 i * fourPacket q 1 j k l) = _
  rw [pack 0 (by decide), pack 1 (by decide)]
  simp at hi
  rcases hi with rfl | rfl <;> simp (config := {decide := true})
    [fourU,fourAt,fourR,fourRest,blank,fourOmul,fourZmul,fourZadd,addZ,mulZ]

private def fourLeft (f : Fin 4 → K) (g : Fin 4 → Fin 4 → Fin 4 → K) :
    Piece (Fin 4) (Fin 4) K :=
  ⟨0,f,fun w => g (w 1) (w 2) (w 3),fun _ _ h => by
    dsimp only
    rw [h 1 (by decide),h 2 (by decide),h 3 (by decide)]⟩

private def fourRight (f : Fin 4 → K) (g : Fin 4 → Fin 4 → Fin 4 → K) :
    Piece (Fin 4) (Fin 4) K :=
  ⟨1,f,fun w => g (w 0) (w 2) (w 3),fun _ _ h => by
    dsimp only
    rw [h 0 (by decide),h 2 (by decide),h 3 (by decide)]⟩

private theorem fourLists (q b : K) :
    Realizes [0,1,1] (fourBase q b) ∧
    Realizes [0,0,1] (fun w => fourBase q b w + fourMove q w) := by
  constructor
  · refine ⟨[fourLeft (fourU q) (fourR b),fourRight (fourAt 1) (fourRest 1),
              fourRight (fourAt 2) (fourRest 2)],rfl,?_⟩
    intro w
    have diag : fourAt 1 (w 0) * fourRest 1 (w 1) (w 2) (w 3) =
        (fourAt 1 (w 1) * fourRest 1 (w 0) (w 2) (w 3) : K) := by
      by_cases s : w 0 = 1 <;> by_cases t : w 1 = 1 <;>
        simp [fourAt,fourRest,fourTriple,s,t,fourZmul,mulZ]
    simp only [fourBase,diag,total,Piece.value,fourLeft,fourRight,addZ]
  · refine ⟨[fourLeft (fourU q) (fun j k l => fourR b j k l + fourPacket q 0 j k l),
              fourLeft (fourAt 1) (fun j k l => fourRest 1 j k l + fourPacket q 1 j k l),
              fourRight (fourAt 2) (fourRest 2)],rfl,?_⟩
    intro w
    have join (a u c x y : K) : (a + (u + c)) + (x+y) = (a+x) + ((u+y)+c) := by
      rw [shuffle,addC (u+c) y,← addA y,addC y u]
    simp only [total,Piece.value,fourLeft,fourRight,fourBase,fourMove,addZ,dist]
    exact join _ _ _ _ _

/-- For every precision h, the two tensors have the same corrected target M.
The second list is impossible for the first tensor alone. -/
theorem fixedFour (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    {B : Budget (Fin 4)} (enough : h ≤ B (· = 0)) :
    ∃ Z G Z' G' : Tensor (Fin 4) (Fin 4) K,
      Valid z m B h 3 Z G ∧ Valid z m B h 3 Z' G' ∧
      (∀ w, Z w + G w = Z' w + G' w) ∧
      Realizes [0,0,1] Z ∧ ¬ Realizes [0,1,1] Z ∧ Realizes [0,1,1] Z' := by
  have nz := arPower hz hm h
  have large := intPowerLarge hm hh
  obtain ⟨b,hb⟩ := divide (z (m^h)) 1 nz
  have inv : z (m^h) * b = 1 := (mulC _ _).trans hb.symm
  have noise := multipleNoise hz large
  have baseDiv (w) : Multiple z (m^h) (fourNoise (z (m^h)) w) := by
    unfold fourNoise
    split
    · exact noise.sub noise.zero ⟨1,by rw [Int.mul_one]⟩
    · exact noise.zero
  let Z' := fourBase (z (m^h)) b
  let G' := fourNoise (z (m^h))
  let A := fourMove (z (m^h))
  let Z := fun w => Z' w + A w
  let G := fun w => G' w - A w
  have same (w) : Z w + G w = Z' w + G' w := by
    rw [addA,addC (A w),subAdd]
  obtain ⟨base,shifted⟩ := fourLists (z (m^h)) b
  exact ⟨Z,G,Z',G',fourValid hz enough inv (fun w => (same w).trans (fourBaseEq inv w))
      (fun w => noise.sub (baseDiv w) (fourMoveDiv hz large w)),
    fourValid hz enough inv (fourBaseEq inv) baseDiv,same,shifted,
    fourObstruction nz (fourUnits (z (m^h)) b),base⟩

end Layer
