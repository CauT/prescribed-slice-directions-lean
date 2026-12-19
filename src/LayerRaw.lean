import LayerBench
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat}
variable {s : Scale K} {b : Budget A} {H : Int} {c : X} {T : Tensor A X K}
variable {l : List X} {al : List A} {bs : List (Piece A X K)}
variable (B : Bench s b H c T bs l al)

include B in
theorem Bench.noiseTest (w : A → X → K)
    (kill : ∀ i, Perp (c::l) (factors bs i) (w i)) (t : A → X)
    (rest : ∀ y, y ≠ t → (∀ i, w i (y i) ≠ 0) →
      s.E (T y * prod (fun i => w i (y i)) al)) :
    s.E (T t * prod (fun i => w i (t i)) al) := by
  apply contractionTest B.sh w kill t s.E s.e.zero s.e.add s.e.sub
  intro y ne
  by_cases dead : prod (fun i => w i (y i)) al = 0
  · rw [dead,mulZ]; exact s.e.zero
  exact rest y ne fun i => liveFactor B.sh.nd _ dead i (B.sh.all i)

include B in
omit [Laws K] in
theorem Bench.gridOne (y : A → X) (i : A) (yi : y i = c) (rest : ∀ j, j ≠ i → y j ≠ c) :
    Level s (-(one b i:Int)) (T y) := by
  have eq : (fun j => y j ≠ c) = (fun j => j ≠ i) :=
    funext fun j => propext ⟨fun h e => h (e.symm ▸ yi),rest j⟩
  have g := B.grid y
  rw [eq] at g
  exact g

theorem Bench.normal (i : A) : ∃ u : K, (∃ x, u * B.S i x = 1) ∧ ∀ x, Level s 0 (u * B.S i x) := by
  obtain ⟨p,_,le⟩ := best s.e B.top (B.S i) (c::l) (by simp)
  obtain ⟨u,_,hu⟩ := le c (B.sh.xa c)
  rw [B.starUnit] at hu
  refine ⟨u,⟨p,hu.symm⟩,?_⟩
  intro x
  obtain ⟨v,sv,hv⟩ := le x (B.sh.xa x)
  rw [hv,swap,← hu,mulO]
  exact s.safe sv

/-- Normalize only the ordinary coordinates. The coefficient at c can
be arbitrarily large: every surviving term that uses it pays g first. -/
theorem Bench.rowBound (i : A) (x : X) (ne : x ≠ c) {g : Int} (le : g ≤ H)
    (price : ∀ j t, j ≠ i → B.piv j t → g ≤ H - one b i) :
    Level s g (B.S i x) := by
  obtain ⟨t,ht,div⟩ := best s.e B.top (B.S i) l (List.ne_nil_of_mem (B.mem ne))
  obtain ⟨a,ha,xa⟩ := div x (B.mem ne)
  rw [xa]
  apply Level.left _ (s.safe ha)
  apply Classical.byContradiction
  intro bad
  have tc : t ≠ c := fun e => (List.nodup_cons.mp B.sh.xn).1 (e ▸ ht)
  have pt : B.piv i t := ⟨tc,fun f => bad (by rw [B.inactive f]; exact s.zero _)⟩
  obtain ⟨q,inv⟩ := divide _ 1 (show B.S i t ≠ 0 from fun e => bad (e ▸ s.zero _))
  let v := fun x => q * B.S i x
  have reg (x) (xc : x ≠ c) : Level s 0 (v x) := by
    obtain ⟨a,sa,eq⟩ := div x (B.mem xc)
    simpa only [v,eq,swap q a,← inv,mulO] using s.safe sa
  have sm := less_inv B.top bad inv.symm
  have r := B.noiseTest _ (B.mixKill pt (scalePerp (B.starKill i) q)) (fun _ => t) (by
    intro y diff live
    let w := fun k => B.mix i v t k (y k)
    have pivot (j) (ji : j ≠ i) (ch : y j ≠ t) : B.piv j (y j) :=
      B.hit (List.mem_cons_of_mem _ (B.other pt j ji)) ch (by
        have nz := live j; rwa [Bench.mix,if_neg ji] at nz)
    have away (j) (ji : j ≠ i) : y j ≠ c := fun e => (pivot j ji (e ▸ Ne.symm tc)).1 e
    obtain ⟨zs,nd,mem,split⟩ := isolate (K:=K) al B.sh.nd i (B.sh.all i)
    have safe (j) (hj : j ∈ zs) : Level s 0 (w j) := by
      have ji := ((mem j).mp hj).2
      simpa only [w,Bench.mix,if_neg ji] using B.reg (B.other pt j ji) (y j)
    have rem := levelProd zs w safe
    have cost (j) (ji : j ≠ i) (ch : y j ≠ t) : Level s H (prod w zs) := by
      have hj := (mem j).mpr ⟨B.sh.all j,ji⟩
      obtain ⟨_,_,sub,eq⟩ := isolate (K:=K) zs nd j hj
      rw [eq]
      exact (B.mixTail pt v ji ch).times (levelProd _ _ (fun k hk => safe k ((sub k).mp hk).1))
    change s.E (T y * prod w al)
    rw [split,swap,show w i = v (y i) by simp [w,Bench.mix]]
    by_cases yi : y i = c
    · have enough : Level s g (T y * prod w zs) := by
        obtain ⟨u,ui,_⟩ := B.sh.axes i i
        by_cases ok : Allowed c y
        · obtain ⟨j,hj⟩ := Classical.not_forall.mp (ok.2 i yi t tc)
          have ji : j ≠ i := fun e => hj (fun h => False.elim (h e))
          have ch : y j ≠ t := fun e => hj (fun _ => e)
          have := price j _ ji (pivot j ji ch)
          exact ((B.gridOne y i yi away).mul (cost j ji ch)).down (by omega)
        exact ((B.off y u i (by rw [yi]; exact away u ui) ok).down le).times rem
      obtain ⟨b,sb,eq⟩ := lvl_iff.mp enough
      rw [yi,show v c = q by simp [v,B.starUnit,mulO],eq,← mulA,mulC]
      exact sb _ sm
    apply (lvl_safe.mp (reg _ yi)) _
    by_cases same : ∀ j, y j = y i
    · obtain ⟨j,ji,_⟩ := B.sh.axes i i
      have ch : y j ≠ t := fun e => diff (funext fun k => (same k).trans ((same j).symm.trans e))
      have diag := B.diagSafe (y i)
      rw [← (show y = fun _ => y i from funext same)] at diag
      exact lvl_noise ((cost j ji ch).left diag) B.pos
    obtain ⟨j,neq⟩ := Classical.not_forall.mp same
    exact lvl_noise ((B.off y j i neq (fun ok => by
      obtain ⟨k,hk⟩ := ok.1
      exact away k (fun e => yi (e ▸ hk)) hk)).times rem) B.pos)
  rw [B.mixProd pt v,show v t = 1 from inv.symm,mulO] at r
  exact s.e.proper (by simpa only [peel] using s.e.sub r (lvl_noise (B.diag t) B.pos))

theorem Bench.raw (i : A) (x : X) (ne : x ≠ c) :
    Level s (H-(one b i:Int)) (B.S i x) :=
  B.rowBound i x ne (by omega) (fun _ _ _ _ => Int.le_refl _)

end Layer
