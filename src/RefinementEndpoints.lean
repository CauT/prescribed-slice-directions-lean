import MidSpec

/-! At either endpoint one can retain the tensor being decomposed. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h d : Nat} {a : Fin d → Nat} {c : Fin d}
variable {Z G : Tensor (Fin d) (Fin d) K}

theorem midIntegral (hz : IntegerMap z) :
    MidSupport z m a 0 h c Z G ↔ Supported z m (axisBudget a) h c Z G := by
  rw [axisIntegral_words hz]
  simp only [MidSupport,Multiple,Int.pow_zero,Int.one_mul]

theorem midPure (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h) :
    (∃ G, MidSupport z m a h h c Z G) ↔ ∃ G, AxisSupport z m a h c Z G := by
  constructor
  · rintro ⟨G,ok⟩
    let keep (y : Fin d → Fin d) := Solo c y ∨ ∀ i j, y i = y j
    let F (y : Fin d → Fin d) := if keep y then G y else 0 - Z y
    refine ⟨F,?_,?_,?_⟩
    · intro y
      by_cases ky : keep y
      · simpa only [F,if_pos ky] using ok.1 y
      obtain ⟨i,hi⟩ := Classical.not_forall.mp (fun e => ky (.inr e))
      obtain ⟨j,hj⟩ := Classical.not_forall.mp hi
      have e := multipleNoise hz (intPowerLarge hm hh)
      have mg : Multiple z (m^h) (Z y + G y) := by
        by_cases zero : Z y + G y = 0
        · rw [zero]; exact e.zero
        exact (ok.2.2 y i j hj zero).2.2 (fun h => ky (.inl h))
      have q := e.sub e.zero (e.sub mg (ok.1 y))
      rw [addSub] at q
      simpa only [F,if_neg ky] using q
    · intro x
      have k : keep (fun _ => x) := .inr fun _ _ => rfl
      simpa only [F,if_pos k] using ok.2.1 x
    intro y i j ne nz
    have ky : keep y := Classical.byContradiction fun n =>
      nz (by simp only [F,if_neg n]; rw [addC,subAdd])
    have solo : Solo c y := ky.resolve_right (fun e => ne (e i j))
    simp only [F,if_pos ky] at nz ⊢
    obtain ⟨al,grid,_⟩ := ok.2.2 y i j ne nz
    refine ⟨al,solo,fun k ck => grid k ck ?_⟩
    obtain ⟨v,_,away⟩ := solo
    have kv : k = v := Classical.byContradiction fun n => away k n ck
    exact kv.symm ▸ away
  rintro ⟨G,ok⟩
  refine ⟨G,ok.1,ok.2.1,?_⟩
  intro y i j ne nz
  obtain ⟨al,solo,grid⟩ := ok.2.2 y i j ne nz
  exact ⟨al,fun k ck _ => grid k ck,fun n => False.elim (n solo)⟩

theorem midIntegralCutoff (hz : IntegerMap z) (hm : 2 ≤ m)
    {slots : List (Fin d)} {w l : Fin d} (hd : 4 ≤ d) (hh : 1 ≤ h)
    (nd : slots.Nodup) (len : slots.length = d-1) (out : w ∉ slots)
    (hl : l ∈ slots) (least : ∀ i ∈ slots, a l ≤ a i) (c : Fin d) :
    (∃ Z G : Tensor (Fin d) (Fin d) K, MidSupport z m a 0 h c Z G ∧ Realizes slots Z) ↔
      axisIntegralCutoff a slots l h ≤ a w := by
  rw [← (axisCutoffs hz hm hd hh nd len out hl least c).2]
  constructor
  · rintro ⟨Z,G,ok,rep⟩
    have sup := (midIntegral hz).mp ok
    exact ⟨Z,G,sup,rep,len ▸ rep.uses,profileLower hz hm hh (by omega) sup⟩
  rintro ⟨Z,G,ok,rep,_⟩
  exact ⟨Z,G,(midIntegral hz).mpr ok,rep⟩

end Layer
