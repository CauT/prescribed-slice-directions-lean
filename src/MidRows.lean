import MidSpec

/-! Clear each ordinary tail before testing the row indexed by a pivot.
At the omitted axis only the ordinary coordinate can survive. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d h b : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int}
variable {s : Scale K} {a : Fin d → Nat} {c : X} {T : Tensor (Fin d) X K}
variable {l : List X} {bs : List (Piece (Fin d) X K)}
variable {B : Bench s (axisBudget a) h c T bs l (indices d)}
variable {S : List (Fin d)} {y : Fin d → X}
variable (p : Pick B S y)
variable (off : ∀ v, ∀ i j, v i ≠ v j → ¬ Solo c v → Level s b (T v))
variable (bh : b ≤ h) (full : l.length ≤ S.length) {w : Fin d} (miss : w ∉ S)
variable {i : Fin d} (hi : i ∈ S)

include p in
theorem midRaw (k : Fin d) (hk : k ∈ S) :
    Level s ((h:Int)-a k) (B.S k (y k)) := by
  have low := B.raw k _ ((p.ord k).mp hk)
  rwa [axisOne] at low

include p off bh full miss hi in
theorem midRows :
    ∃ C : Fin d → X → K, (∀ j, Perp (c::l) (factors bs j) (C j)) ∧
      (∀ j, C j (y i) = B.S j (y j)) ∧ C i c = 1 ∧
      (∀ j, j ≠ i → Level s h (C j c)) ∧
      ∀ v, v ≠ (fun _ => y i) → (∀ j, C j (v j) ≠ 0) →
        (∀ j, v j = y i ∨ v j = c ∧ j ∈ S) ∧
        Level s b (T v) ∧ (Level s h (T v) ∨ ∃ j ∈ S, j ≠ i ∧ v j = c) := by
  let C := fun j x => if j = i then B.S i x else
    B.S j (y j) * B.R j (y i) x - B.R j (y i) (y j) * B.S j x
  have pi := p.piv i hi
  have star (j) (ji : j ≠ i) : C j c = 0 - B.R j (y i) (y j) := by
    have zero : B.R j (y i) c = 0 := by
      rw [Bench.R,(B.fr j).coeff _ (List.mem_cons_of_mem c (B.other pi j ji)) _ (by simp),
        if_neg (Ne.symm pi.1)]
    simp only [C,if_neg ji,zero,B.starUnit,mulZ,mulO]
  have absent (j) (no : j ∉ S) : C j c = 0 := by
    have ji : j ≠ i := fun e => no (e.symm ▸ hi)
    have yc : y j = c := Classical.byContradiction fun n => no ((p.ord j).mpr n)
    rw [star j ji,yc,Bench.R,(B.fr j).coeff _ (List.mem_cons_of_mem _ (B.other pi j ji))
      _ (by simp),if_neg (Ne.symm pi.1),subS]
  refine ⟨C,?_,?_,by simp [C,B.starUnit],?_,?_⟩
  · intro j
    by_cases ji : j = i
    · subst j; simpa only [C,if_pos rfl] using B.starKill i
    simp only [C,if_neg ji]
    exact subPerp (scalePerp ((B.fr j).kill _ (B.other pi _ ji)) _) (scalePerp (B.starKill _) _)
  · intro j
    by_cases ji : j = i
    · subst j; simp [C]
    have free := B.other pi _ ji
    simp only [C,if_neg ji,B.unit free,B.inactive free,mulO,mulZ,subZ]
  · intro j ji
    by_cases hj : j ∈ S
    · rw [star j ji]
      exact (s.zero _).sub (B.tail (B.other pi _ ji) _ (fun eq =>
        ji (B.unique (p.piv _ hj) (eq.symm ▸ pi))))
    rw [absent j hj]; exact s.zero _
  intro v diff live
  have shape (j) : v j = y i ∨ v j = c ∧ j ∈ S := by
    have nz := live j
    by_cases eq : v j = c
    · exact .inr ⟨eq,Classical.byContradiction fun no => nz (by rw [eq,absent j no])⟩
    left
    by_cases ji : j = i
    · subst j
      simp only [C,if_pos rfl] at nz
      exact p.only full _ _ (B.hit (List.mem_cons_self ..) eq nz)
    apply Classical.byContradiction
    intro ne
    by_cases same : v j = y j
    · apply nz
      simp only [C,if_neg ji,same,mulC (B.S j (y j)),subS]
    have f : v j ∈ (B.fr j).free := Classical.byContradiction
      (fun no => same (p.only full j (v j) ⟨eq,no⟩))
    have zero : B.R j (y i) (v j) = 0 := by
      rw [Bench.R,(B.fr j).coeff _ (List.mem_cons_of_mem _ (B.other pi _ ji))
        _ (List.mem_cons_of_mem _ f),if_neg ne]
    exact nz (by simp only [C,if_neg ji,zero,B.inactive f,mulZ,mulZ,subS])
  have vw := (shape w).resolve_right fun e => miss e.2
  obtain ⟨k,hk⟩ := Classical.not_forall.mp (show ¬∀ k, v k = y i from fun e => diff (funext e))
  have ne : v k ≠ v w := by rwa [vw]
  refine ⟨shape,?_⟩
  by_cases yes : Allowed c v
  · have extra (r : Fin d) : ∃ j ∈ S, j ≠ r ∧ v j = c := by
      apply Classical.byContradiction
      intro no
      have vk := (shape k).resolve_left hk
      have kr : k = r := Classical.byContradiction fun u => no ⟨k,vk.2,u,vk.1⟩
      subst r
      exact yes.2 k vk.1 _ pi.1 fun j jk => (shape j).resolve_right fun e => no ⟨j,e.2,jk,e.1⟩
    refine ⟨off v k w ne ?_,.inr (extra i)⟩
    rintro ⟨r,_,one⟩
    obtain ⟨j,_,jr,hj⟩ := extra r
    exact one j jr hj
  have big := B.off v k w ne yes
  exact ⟨big.down (by omega),.inl big⟩

end Layer
