import MidRows

/-! The two alternatives for a cleared contraction.
If one coefficient is already divisible by the precision, keep the rows
unnormalized. Otherwise divide them all by the chosen pivot powers. -/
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

private theorem midSplit (f : Fin d → K) (mem : i ∈ S) :
    prod f S = f i * prod f (S.erase i) :=
  (prodPerm f (Tabulate.permErase i S mem)).symm

include p off bh full miss hi in
theorem midHeavy (ai : a i ≤ h) {j : Fin d} (hj : j ∈ S) (ij : i ≠ j) (high : Level s h (B.S j (y j))) :
    let F := (S.erase i).erase j
    Level s ((b:Int) + h + ((F.length:Int)*h - total a F))
      (prod (fun k => B.S k (y k)) S) := by
  intro F
  obtain ⟨C,kill,atY,atC,reg,key⟩ := midRows p off bh full miss hi
  have shrink (v : Fin d → X) (same : ∀ k, k ∉ S → v k = y i) :
      prod (fun k => C k (v k)) (indices d) = prod (fun k => C k (v k)) S := by
    apply restrictProd B.sh.nd p.nd (fun k _ => B.sh.all k)
    intro k _ hk
    have yc : y k = c := Classical.byContradiction fun n => hk ((p.ord k).mpr n)
    rw [same k hk,atY,yc,B.starUnit]
  have hji := p.nd.mem_erase_iff.mpr ⟨ij.symm,hj⟩
  have main := B.test C kill (fun _ => y i) ((b:Int) + h + ((F.length:Int)*h - total a F)) (by
    intro v diff live
    obtain ⟨shape,lv,_⟩ := key v diff live
    have si : Level s 0 (C i (v i)) := by
      rcases shape i with e | ⟨e,_⟩
      · rw [e,atY]; exact (midRaw p _ hi).down (by omega)
      rw [e,atC]; exact s.one
    have sj : Level s h (C j (v j)) := by
      rcases shape j with e | ⟨e,_⟩
      · rw [e,atY]; exact high
      rw [e]; exact reg _ ij.symm
    have tail := signedBound s h a (fun k => C k (v k)) F (by
      intro k hk
      dsimp only
      have ki := (p.nd.mem_erase_iff.mp (List.mem_of_mem_erase hk)).1
      rcases shape k with e | ⟨e,_⟩
      · rw [e,atY]; exact midRaw p k (List.mem_of_mem_erase (List.mem_of_mem_erase hk))
      rw [e]; exact (reg _ ki).down (by omega))
    rw [shrink v (fun k hk => (shape k).resolve_right fun e => hk e.2),
      midSplit _ hi,midSplit _ hji,← mulA,← mulA]
    exact ((lv.times si).mul sj).mul tail)
  rw [shrink _ (fun _ _ => rfl)] at main
  simp only [atY] at main
  exact B.readDiagonal main

private theorem midNoise {n : Int} {x u v : K} (top : TopRing s.E)
    (low : ¬ Level s n x) (inv : u*x = 1) (lv : Level s n v) : s.E (u*v) := by
  obtain ⟨k,sk,eq⟩ := lvl_iff.mp lv
  rw [eq,← mulA,mulC]
  exact sk _ (less_inv top low inv)

include p off bh full miss hi in
theorem midLight (ai : a i ≤ h) (low : ∀ k ∈ S, ¬ Level s h (B.S k (y k))) :
    ∃ j ∈ S, i ≠ j ∧ Level s ((b:Int)+h) (B.S i (y i)*B.S j (y j)) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨C,kill,atY,atC,reg,key⟩ := midRows p off bh full miss hi
  let t := fun k => Classical.choose (divide _ 1 (p.live k))
  have inv (k) : t k * B.S k (y k) = 1 := (Classical.choose_spec (divide _ 1 (p.live k))).symm
  let W := fun k e => t k * C k e
  have unit (k) : W k (y i) = 1 := by simp only [W,atY,inv]
  have main := B.noiseTest W (fun k => scalePerp (kill k) (t k)) (fun _ => y i) (by
    intro v diff live
    obtain ⟨shape,lv,alt⟩ := key v diff (fun k dead => live k (by simp only [W,dead,mulZ]))
    have si : Level s 0 (C i (v i)) := by
      rcases shape i with e | ⟨e,_⟩
      · rw [e,atY]; exact (midRaw p _ hi).down (by omega)
      rw [e,atC]; exact s.one
    have safe (k) (ki : k ≠ i) : Level s 0 (W k (v k)) := by
      rcases shape k with e | ⟨e,hk⟩
      · rw [e,unit]; exact s.one
      rw [e]
      have n := midNoise B.top (low k hk) (inv k) (reg k ki)
      exact s.safe (fun _ x => s.e.mul n x)
    let V := fun k => W k (v k)
    obtain ⟨rest,nd,mem,split⟩ := isolate (K:=K) (indices d) B.sh.nd i (B.sh.all i)
    have rem (L : List (Fin d)) (sub : ∀ k ∈ L, k ∈ rest) :
        Safe s.E (C i (v i) * prod V L) :=
      lvl_safe.mp (si.times (levelProd _ V fun k hk => safe k ((mem k).mp (sub k hk)).2))
    change s.E (T v * prod V (indices d))
    rw [split]
    have vi : V i = t i * C i (v i) := rfl
    rw [vi]
    letI : Std.Associative (α := K) (· * ·) := ⟨mulA⟩
    letI : Std.Commutative (α := K) (· * ·) := ⟨mulC⟩
    rcases alt with high | ⟨j,hj,ji,star⟩
    · have noise := midNoise B.top (low i hi) (inv i) high
      rw [show T v * (t i * C i (v i) * prod V rest) =
        (C i (v i) * prod V rest) * (t i * T v) by ac_rfl]
      exact rem rest (fun _ => id) _ noise
    obtain ⟨L,_,sub,split'⟩ := isolate (K:=K) rest nd j ((mem j).mpr ⟨B.sh.all j,ji⟩)
    have noise := midNoise B.top (show ¬ Level s ((b:Int)+h) (B.S i (y i)*B.S j (y j)) from
      fun hn => no ⟨j,hj,ji.symm,hn⟩)
      (show t i*t j * (B.S i (y i)*B.S j (y j)) = 1 by
        rw [show t i*t j * (B.S i (y i)*B.S j (y j)) =
          t i * B.S i (y i) * (t j * B.S j (y j)) by ac_rfl,inv,inv,mulO])
      (lv.mul (reg j ji))
    rw [split',show V j = t j * C j c by simp only [V,W,star],
      show T v * (t i * C i (v i) * (t j * C j c * prod V L)) =
        C i (v i) * prod V L * (t i*t j * (T v * C j c)) by ac_rfl]
    exact rem L (fun k hk => ((sub k).mp hk).1) _ noise)
  rw [prodUnit _ _ (fun k _ => unit k),mulO] at main
  exact s.e.proper (peel (T (fun _ => y i)) 1 ▸ s.e.sub main (lvl_noise (B.diag _) B.pos))

end Layer
