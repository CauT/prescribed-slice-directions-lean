import AxisSpec
import ProfileCore
/-! Embed the single-star support into ordinary-set budgets, preserving
the exact cap on every face and putting zero on smaller supports. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {d n : Nat} {K : Type}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat} {a : Fin d → Nat}
variable {c : Fin n} {Z G : Tensor (Fin d) (Fin n) K}

noncomputable def axisBudget (a : Fin d → Nat) : Budget (Fin d) :=
  fun P => if e : ∃ i, P = (fun j => j ≠ i) then a (Classical.choose e) else 0

theorem axisOne (a : Fin d → Nat) (i : Fin d) :
    one (axisBudget a) i = a i := by
  have e : ∃ j : Fin d, (fun k => k ≠ i) = (fun k => k ≠ j) := ⟨i,rfl⟩
  rw [one,axisBudget,dif_pos e]
  apply congrArg a
  exact Classical.byContradiction fun ne =>
    (Iff.of_eq (congrFun (Classical.choose_spec e) _)).mp ne rfl

theorem axisSingleton (hd : 3 ≤ d) (a : Fin d → Nat) (i : Fin d) :
    axisBudget a (· = i) = 0 := by
  obtain ⟨x,y,w,xy,xw,yw⟩ := threeAxes hd
  apply dif_neg
  rintro ⟨j,eq⟩
  obtain ⟨k,ki,kj⟩ := twoOthers x y w xy xw yw i j
  exact ki ((Iff.of_eq (congrFun eq k)).mpr kj)

theorem axisFace (a : Fin d → Nat) {y : Fin d → Fin n} {k : Fin d}
    (star : y k = c) (other : ∀ r, r ≠ k → y r ≠ c) :
    axisBudget a (fun i => y i ≠ c) = a k := by
  rw [show (fun i => y i ≠ c) = (· ≠ k) from
    funext fun i => propext ⟨fun h e => h (e.symm ▸ star),other i⟩]
  exact axisOne a k

omit [Laws K] [Sub K] in
theorem axisSupported (ok : AxisSupport z m a h c Z G) :
    Supported z m (axisBudget a) h c Z G := by
  refine ⟨ok.1,ok.2.1,?_⟩
  intro y i j ne nz
  obtain ⟨allowed,⟨w,yw,rest⟩,grid⟩ := ok.2.2 y i j ne nz
  exact ⟨allowed,(axisFace a yw rest).symm ▸ grid w yw⟩

omit [Laws K] [Sub K] in
/-- An equivalent, literal word test. Each permitted off-diagonal word
has one star, with two distinct ordinary labels elsewhere. -/
theorem axisSupport_words (hd : 3 ≤ d) :
    AxisSupport z m a h c Z G ↔
    (∀ y, ∃ k : Int, G y = z (m^h*k)) ∧
    (∀ x, Z (fun _ => x) + G (fun _ => x) = 1) ∧
    ∀ y, ∀ i j, y i ≠ y j → Z y + G y ≠ 0 →
      ∃ k, y k = c ∧ (∀ l, l ≠ k → y l ≠ c) ∧
        (∃ u v, u ≠ k ∧ v ≠ k ∧ y u ≠ y v) ∧
        ∃ p : Int, z (m ^ a k) * (Z y + G y) = z p := by
  constructor
  · rintro ⟨grid,diag,off⟩
    refine ⟨grid,diag,?_⟩
    intro y i j ne nz
    obtain ⟨allow,⟨k,hk,rest⟩,cap⟩ := off y i j ne nz
    refine ⟨k,hk,rest,?_,cap k hk⟩
    obtain ⟨x,t,w,xt,xw,tw⟩ := threeAxes hd
    obtain ⟨u,uk,_⟩ := twoOthers x t w xt xw tw k k
    apply Classical.byContradiction
    intro no
    exact allow.2 k hk _ (rest u uk) fun v vk =>
      Classical.byContradiction fun diff => no ⟨v,u,vk,uk,diff⟩
  rintro ⟨grid,diag,off⟩
  refine ⟨grid,diag,?_⟩
  intro y i j ne nz
  obtain ⟨k,hk,rest,⟨u,v,uk,vk,uv⟩,cap⟩ := off y i j ne nz
  have unique (l) (hl : y l = c) : l = k :=
    Classical.byContradiction fun diff => rest l diff hl
  refine ⟨⟨⟨k,hk⟩,?_⟩,⟨k,hk,rest⟩,fun l hl => unique l hl ▸ cap⟩
  intro l hl t _ const
  obtain rfl := unique l hl
  exact uv ((const u uk).trans (const v vk).symm)

omit [Laws K] [Sub K] in
theorem axisSupport_uniform (u : Nat) :
    AxisSupport z m (fun _ => u) h c Z G ↔ Pure z m u h c Z G := by
  constructor
  · rintro ⟨grid,diag,off⟩
    refine ⟨grid,diag,?_⟩
    intro y i j ne nz
    obtain ⟨allow,only,pay⟩ := off y i j ne nz
    obtain ⟨k,hk⟩ := allow.1
    exact ⟨only,allow,pay k hk⟩
  rintro ⟨grid,diag,off⟩
  refine ⟨grid,diag,?_⟩
  intro y i j ne nz
  obtain ⟨only,allow,pay⟩ := off y i j ne nz
  exact ⟨allow,only,fun _ _ => pay⟩

theorem axisValid (hz : IntegerMap z) (hd : 3 ≤ d) (ok : AxisSupport z m a h c Z G) :
    Valid z m (axisBudget a) h c Z G :=
  (support_iff hz hd).mpr (axisSupported ok)

/-- Reading the face budget without an encoding by subsets. A sole star
uses its own axis cap. With more than one star the coefficient is integral. -/
theorem axisIntegral_words (hz : IntegerMap z) :
    Supported z m (axisBudget a) h c Z G ↔
    (∀ y, ∃ k : Int, G y = z (m^h*k)) ∧
    (∀ x, Z (fun _ => x) + G (fun _ => x) = 1) ∧
    ∀ y, ∀ i j, y i ≠ y j → Z y + G y ≠ 0 →
      Allowed c y ∧
      (∀ k, y k = c → (∀ r, r ≠ k → y r ≠ c) →
        ∃ p : Int, z (m ^ a k) * (Z y + G y) = z p) ∧
      (¬ Solo c y → ∃ p : Int, Z y + G y = z p) := by
  refine and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun y => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => forall_congr' fun _ => and_congr_right fun _ => ?_
  by_cases solo : Solo c y
  · refine ⟨fun g => ⟨fun k s o => (axisFace a s o) ▸ g,fun n => False.elim (n solo)⟩,?_⟩
    obtain ⟨k,s,o⟩ := solo
    rw [axisFace a s o]
    exact fun p => p.1 k s o
  have zero : axisBudget a (fun i => y i ≠ c) = 0 := by
    apply dif_neg
    rintro ⟨k,e⟩
    exact solo ⟨k,Classical.byContradiction (fun no => (Iff.of_eq (congrFun e k)).mp no rfl),
      fun i => (Iff.of_eq (congrFun e i)).mpr⟩
  rw [zero,Int.pow_zero,hz.one,mulC,mulO]
  exact ⟨fun g => ⟨fun k s o => False.elim (solo ⟨k,s,o⟩),fun _ => g⟩,fun p => p.2 solo⟩

end Layer
