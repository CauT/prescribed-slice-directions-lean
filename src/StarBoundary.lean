import StarCore
import StarFrame

/-! Test one normalized star row against ordinary free rows on the other axes.
With only one ordinary label, every off-target entry of a free row is zero. -/
namespace Star
open Diagonal Diagonal.Laws Bands
open scoped Classical
variable {A X K : Type}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {E F : K → Prop} {q r : K} {T : Tensor A X K} {c : X}
variable {bs : List (Piece A X K)} {l : List X}
variable {E₀ : K → Prop} {al : List A}
variable {fr : ∀ i, Frame E₀ l c (factors bs i)}

omit [Sub K] [Laws K] in
theorem Core.larger (core : Core E q r fr) (ef : Extends E F) : Core F q r fr :=
  ⟨core.prev.trans ef,core.count,core.part,fun i x hx t ht pt =>
    (core.small i x hx t ht pt).extend ef⟩

/-- A second ordinary label is needed to incur a second factor of q.
Otherwise even the weaker q*r control suffices, since the row is a coordinate row. -/
theorem offRow (s : Sheet bs T l c al) (h : Control E q r c T) (core : Core E q r fr)
    (i : A) {t : X} (ft : t ∈ (fr i).free) (x : X) (ne : x ≠ t) :
    Tiny E (q*q) ((fr i).row t x) := by
  by_cases free : x ∈ c :: (fr i).free
  · rw [(fr i).coeff t (List.mem_cons_of_mem _ ft) x free,if_neg ne]
    exact tinyZero h.e _
  · have xc : x ≠ c := fun eq => free (List.mem_cons.mpr (.inl eq))
    have tc : t ≠ c := fun eq => (List.nodup_cons.mp s.xn).1 (eq ▸ (fr i).sub t ft)
    rcases h.single with same | unique
    · subst r
      exact core.small i t ft x ((List.mem_cons.mp (s.xa x)).resolve_left xc)
        (fun hx => free (List.mem_cons_of_mem c hx))
    · exact False.elim (ne (unique x t xc tc))

theorem oneStar (s : Sheet bs T l c al) (h : Control E q r c T) (core : Core E q r fr)
    (i : A) (v : X → K) (kill : Perp (c::l) (factors bs i) v)
    (safe : ∀ x, Safe E (v x)) (free : ∀ x, x ∈ (fr i).free → v x = 0)
    (t : X) (ht : t ∈ l) : Tiny E q (v t) := by
  by_cases ft : t ∈ (fr i).free
  · rw [free t ft]
    exact tinyZero h.e _
  let w := fun j : A => if j = i then v else (fr j).row t
  have fm := core.part t ht i ft
  have perp (j) : Perp (c::l) (factors bs j) (w j) := by
    by_cases ji : j = i
    · subst j
      simpa [w] using kill
    · simp only [w,if_neg ji]
      exact (fr j).kill t (fm j ji)
  have sw (j x) : Safe E (w j x) := by
    by_cases ji : j = i
    · simp only [w,if_pos ji]
      exact safe x
    · simp only [w,if_neg ji]
      exact core.prev.2 _ ((fr j).safe _ (fm j ji) x (s.xa _))
  have off (j : A) (ji : j ≠ i) (x : X) (ne : x ≠ t) : Tiny E (q*q) (w j x) := by
    simp only [w,if_neg ji]
    exact offRow s h core j (fm j ji) x ne
  have other (x) (ne : x ≠ t) : ∃ j, Tiny E q (w j x) := by
    obtain ⟨j,ji,_⟩ := s.axes i i
    exact ⟨j,(off j ji x ne).drop h.sq⟩
  have outside (y : A → X) (ok : Allowed c y) :
      ∃ j, Tiny E (q*q) (w j (y j)) := by
    have tc : t ≠ c := fun eq => (List.nodup_cons.mp s.xn).1 (eq ▸ ht)
    apply Classical.byContradiction
    intro no
    have same (j : A) (ji : j ≠ i) : y j = t :=
      Classical.byContradiction fun ne => no ⟨j,off j ji _ ne⟩
    obtain ⟨j,jc⟩ := ok.1
    have ji : j = i := Classical.byContradiction fun ne => tc ((same j ne).symm.trans jc)
    exact ok.2 i (ji ▸ jc) t tc same
  have test := probe s h.toProfile (d:=q) (fun _ t => t.drop h.sr) w perp sw t other
    (fun y _ _ _ ok => outside y ok)
  rw [prodSingle al s.nd s.all _ i (by
    intro j ji
    simp only [w,if_neg ji]
    rw [(fr j).coeff _ (List.mem_cons_of_mem c (fm j ji)) _ (List.mem_cons_of_mem c (fm j ji)),
      if_pos rfl])] at test
  simpa [w] using test

/-- Normalize the whole row, including its unit entry at the star. An ordinary
pivot would be both one and small by the single-star test. -/
theorem boundaryAxis (s : Sheet bs T l c al) (h : Control E q r c T)
    (core : Core E q r fr) (i : A) :
    ∃ F, Noise F ∧ Extends E F ∧ ∀ t, t ∈ l → Tiny F q ((fr i).row c t) := by
  let z := (fr i).row c
  have zc : z c = 1 := ((fr i).coeff c (by simp) c (by simp)).trans (if_pos rfl)
  obtain ⟨F,nf,ef,p,_,le⟩ := pivot h.e z (c::l) (by simp)
  obtain ⟨a,_,eq⟩ := le c (s.xa c)
  rw [zc] at eq
  let v := fun t => a * z t
  have sv (t) : Safe F (v t) := by
    obtain ⟨b,sb,hb⟩ := le t (s.xa t)
    dsimp only [v]
    rw [hb,swap a b,← eq,mulO]
    exact sb
  have zero (t) (ht : t ∈ (fr i).free) : v t = 0 := by
    have tc : t ≠ c := fun eq => (List.nodup_cons.mp s.xn).1 (eq ▸ (fr i).sub t ht)
    dsimp only [v,z]
    rw [(fr i).coeff _ (by simp) _ (List.mem_cons_of_mem c ht),if_neg tc,mulZ]
  have small := oneStar s (h.extend nf ef) (core.larger ef) i v
    (scalePerp ((fr i).extra (core.count i)) a) sv zero
  refine ⟨F,nf,ef,?_⟩
  by_cases pc : p = c
  · rw [pc,zc,mulO] at eq
    intro t ht
    simpa only [v,← eq,mulC (1 : K),mulO] using small t ht
  · obtain ⟨u,hu,pu⟩ := small p ((List.mem_cons.mp (s.xa p)).resolve_left pc)
    have unit : F 1 := (eq.trans pu).symm ▸ ef.2 _ h.sq _ hu
    exact False.elim (nf.proper unit)

end Star
