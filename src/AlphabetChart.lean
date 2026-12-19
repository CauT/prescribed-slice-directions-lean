import AlphabetPivot

/-! Extract a common label and test its diagonal. The conclusion concerns
an actual nonzero entry of the given tensor, before optimizing over tensors. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {s : Scale K} {b : Budget A} {H : Int} {c : X} {T : Tensor A X K}
variable {l : List X} {al : List A} {bs : List (Piece A X K)}
variable (B : Bench s b H c T bs l al)
variable (off : ∀ v, ∀ i j, v i ≠ v j → ¬ (∀ x, ∃ k, v k = x) → Level s H (T v))

include B off in
theorem Bench.alphabetRows :
    ∃ t, ∃ w : A → X → K, (∀ i, Perp (c::l) (factors bs i) (w i)) ∧
      (∀ i, w i t = 1) ∧ (∀ i x, x ≠ t → Level s H (w i x)) ∧
      ∀ i x, x ≠ t → w i x ≠ 0 → i ∈ bs.map Piece.axis := by
  by_cases ex : ∃ i x, x ≠ c ∧ ¬ Level s H (B.S i x)
  case neg =>
    exact ⟨c,B.S,B.starKill,B.starUnit,
      fun i x xc => Classical.byContradiction fun h => ex ⟨i,x,xc,h⟩,
      fun _ _ ne live => B.used (B.hit (by simp) ne live)⟩
  obtain ⟨i,x,xc,bad⟩ := ex
  obtain ⟨t,p,other,out,only⟩ := B.alphabetLow off xc bad
  obtain ⟨q,unit,cost⟩ := B.alphabetFlip off p other out only
  let v := fun y => q * B.S i y
  refine ⟨t,B.mix i v t,B.mixKill p (scalePerp (B.starKill i) q),?_,?_,?_⟩
  · intro k
    by_cases ki : k = i
    · rw [Bench.mix,if_pos ki]; exact unit
    rw [Bench.mix,if_neg ki]; exact B.unit (B.other p k ki)
  · intro k y ne
    by_cases ki : k = i
    · rw [Bench.mix,if_pos ki]
      by_cases yc : y = c
      · simpa only [v,yc,B.starUnit,mulO] using cost
      have free : y ∈ (B.fr i).free := Classical.byContradiction fun f => ne (only y ⟨yc,f⟩)
      simpa only [v,B.inactive free,mulZ] using s.zero H
    exact B.mixTail p v ki ne
  intro k y ne live
  by_cases ki : k = i
  · exact ki.symm ▸ B.used p
  rw [Bench.mix,if_neg ki] at live
  exact B.used (B.hit (List.mem_cons_of_mem _ (B.other p k ki)) ne live)

include B off in
theorem Bench.alphabetHit :
    ∃ t y, ∃ S : List A, (∃ i j, y i ≠ y j) ∧ S.Nodup ∧
      (∀ i, i ∈ S ↔ y i ≠ t) ∧ (∀ i ∈ S, i ∈ bs.map Piece.axis) ∧
      (¬ Level s H (T y)) ∧
      ¬ Level s (1 - (S.length:Int)*H) (T y) := by
  obtain ⟨t,w,kill,unit,tail,used⟩ := B.alphabetRows off
  obtain ⟨S,y,nd,ne,ord,live,small⟩ := B.witness w kill t unit
  obtain ⟨i⟩ := B.sh.first
  have pos := B.pos
  have tails (k) (hk : k ∈ S) := tail k _ ((ord k).mp hk)
  have power := powBound s H (fun k => w k (y k)) S tails
  have large : 0 < (S.length:Int)*H :=
    Int.mul_pos (by have := List.length_pos.mpr ne; omega) pos
  have bad : ¬ Level s 0 (T y) := fun h => small ((power.left h).down (by omega))
  have diff : ∃ j, y j ≠ y i := by
    apply Classical.byContradiction
    intro no
    have same : y = fun _ => y i := funext fun j => Classical.byContradiction fun e => no ⟨j,e⟩
    exact bad (by rw [same]; exact B.diagSafe _)
  obtain ⟨j,neq⟩ := diff
  exact ⟨t,y,S,⟨j,i,neq⟩,nd,ord,fun k hk => used k _ ((ord k).mp hk) (live k),
    fun high => bad (high.down (by omega)),
    fun lev => small ((lev.mul power).down (by omega))⟩

end Layer
