import LayerSize
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat}
variable {s : Scale K} {b : Budget A} {H : Int} {c : X} {T : Tensor A X K}
variable {l : List X} {al : List A} {bs : List (Piece A X K)}
variable (B : Bench s b H c T bs l al)
variable {S : List A} {y : A → X}

def Bench.Strict : Prop := ∀ i t, B.piv i t → (one b i : Int) < H

theorem Bench.safe (gt : B.Strict) (i : A) (x : X) : Level s 0 (B.S i x) := by
  by_cases z : B.S i x = 0
  · rw [z]; exact s.zero _
  by_cases tc : x = c
  · rw [tc,B.starUnit]; exact s.one
  have p := B.hit (by simp) tc z
  exact (B.raw i x tc).down (by have := gt i x p; omega)

theorem Bench.double (gt : B.Strict) {x : A → X}
    (only : ∀ i t, B.piv i t → t = x i) {i j : A} {t : X}
    (p : B.piv i t) (ji : j ≠ i) (y : A → X) (yi : y i = c) (pj : B.piv j (y j))
    (rest : ∀ k, k ≠ i → k ≠ j → y k = t) : Level s (-(two b i j:Int)) (T y * B.S j (y j)) := by
  let w := fun k => if k = j then B.S j else B.mix i (B.S i) t k
  have wj : w j = B.S j := if_pos rfl
  have wi : w i = B.S i := by rw [show w i = _ from if_neg (Ne.symm ji),Bench.mix,if_pos rfl]
  have wk (k : A) (ki : k ≠ i) (kj : k ≠ j) : w k = B.R k t := by
    simp only [w,if_neg kj,Bench.mix,if_neg ki]
  have kill (k : A) : Perp (c::l) (factors bs k) (w k) := by
    by_cases kj : k = j
    · subst k; rw [wj]; exact B.starKill j
    · rw [show w k = _ from if_neg kj]; exact B.mixKill p (B.starKill i) k
  have eq : prod (fun k => w k (y k)) al = B.S j (y j) := by
    rw [prodSingle al B.sh.nd B.sh.all _ j (by
      intro k kj
      by_cases ki : k = i
      · subst k; rw [wi,yi,B.starUnit]
      · rw [wk k ki kj,rest k ki kj]; exact B.unit (B.other p k ki)),wj]
  rw [← eq]
  have hh := B.pos
  apply B.test w kill y (-(two b i j:Int))
  intro u ne live
  have safe (k : A) : Level s 0 (w k (u k)) := by
    by_cases kj : k = j
    · subst k; rw [wj]; exact B.safe gt _ _
    · rw [show w k = _ from if_neg kj]; exact B.mixSafe p (B.safe gt i) k _
  have mul := levelProd al (fun k => w k (u k)) (fun k _ => safe k)
  by_cases solo : Solo c u
  · by_cases err : ∃ k, k ≠ i ∧ k ≠ j ∧ u k ≠ t
    · obtain ⟨k,ki,kj,diff⟩ := err
      have small := levelAt B.sh.nd B.sh.all (fun k => w k (u k)) safe k
        (show Level s H (w k (u k)) by rw [wk k ki kj]; exact B.tail (B.other p k ki) _ diff)
      obtain ⟨r,hr,away⟩ := solo
      have high : (one b r : Int) < H := by
        by_cases ri : r = i
        · subst r; exact gt _ _ p
        by_cases rj : r = j
        · subst r; exact gt _ _ pj
        have nz := live r
        rw [wk r ri rj] at nz
        exact False.elim ((B.hit (List.mem_cons_of_mem _ (B.other p r ri))
          (fun e => p.1 (e.symm.trans hr)) nz).1 hr)
      exact ((B.gridOne u r hr away).mul small).down (by omega)
    have fixed (k : A) (ki : k ≠ i) (kj : k ≠ j) : u k = t :=
      Classical.byContradiction fun diff => err ⟨k,ki,kj,diff⟩
    obtain ⟨r,hr,away⟩ := solo
    by_cases ri : r = i
    · subst r
      have nz := live j
      rw [wj] at nz
      have uj := (only j _ (B.hit (by simp) (away j ji) nz)).trans (only j _ pj).symm
      apply False.elim ∘ ne
      funext k
      by_cases ki : k = i
      · subst k; exact hr.trans yi.symm
      by_cases kj : k = j
      · subst k; exact uj
      exact (fixed k ki kj).trans (rest k ki kj).symm
    have rj : r = j := Classical.byContradiction fun nrj => p.1 ((fixed r ri nrj).symm.trans hr)
    subst r
    have nz := live i
    rw [wi] at nz
    have ui := (only i _ (B.hit (by simp) (away i ji.symm) nz)).trans (only i _ p).symm
    have off : ¬ Allowed c u := by
      intro ok
      apply ok.2 j hr t p.1
      intro k kj
      by_cases ki : k = i
      · subst k; exact ui
      exact fixed k ki kj
    exact ((B.off u j i (fun e => away i ji.symm (e.symm.trans hr)) off).down (by omega)).times mul
  · have away (k) (ki : k ≠ i) (kj : k ≠ j) : u k ≠ c := by
      intro eq
      have nk := live k
      rw [wk k ki kj] at nk
      exact (B.hit (List.mem_cons_of_mem _ (B.other p k ki))
        (fun e => p.1 (e.symm.trans eq)) nk).1 eq
    by_cases some : ∃ k, u k = c
    · obtain ⟨k,hk⟩ := some
      have ui : u i = c := by
        apply Classical.byContradiction
        intro noti
        have kj : k = j := Classical.byContradiction fun ne =>
          away k (fun e => noti (e ▸ hk)) ne hk
        subst k
        exact solo ⟨j,hk,fun r rj => by
          by_cases ri : r = i
          · rwa [ri]
          exact away r ri rj⟩
      have uj : u j = c := Classical.byContradiction fun notj =>
        solo ⟨i,ui,fun r ri => by
          by_cases rj : r = j
          · rwa [rj]
          exact away r ri rj⟩
      have eq : (fun k => u k ≠ c) = (fun k => k ≠ i ∧ k ≠ j) :=
        funext fun k => propext ⟨fun q => ⟨fun e => q (e.symm ▸ ui),fun e => q (e.symm ▸ uj)⟩,
          fun q => away k q.1 q.2⟩
      have grid := B.grid u
      rw [eq] at grid
      exact grid.times mul
    · have clean : Level s 0 (T u) := by
        by_cases same : ∀ k, u k = u i
        · rw [show u = fun _ => u i from funext same]
          exact B.diagSafe _
        obtain ⟨k,nk⟩ := Classical.not_forall.mp same
        exact (B.off u k i nk (fun ok => some ok.1)).down (by omega)
      exact (clean.times mul).down (by omega)


theorem lastVal (e : Noise s.E) (top : TopRing s.E) (f : A → K) (L : List A) (ne : L ≠ []) :
    ∃ j ∈ L, ∀ k ∈ L, ∃ u, Safe s.E u ∧ f j = u * f k := by
  induction L with
  | nil => exact False.elim (ne rfl)
  | cons a L ih =>
    by_cases nil : L = []
    · subst L
      exact ⟨a,by simp,by intro k hk; simp at hk; subst k; exact ⟨1,safeOne _,by rw [mulC,mulO]⟩⟩
    obtain ⟨j,hj,p⟩ := ih nil
    obtain ⟨F,u,su,w,sw,rel⟩ := comparable e (f a) (f j)
    rw [top _ u su] at sw
    rcases rel with ja|aj
    · refine ⟨j,List.mem_cons_of_mem _ hj,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|inL
      · exact ⟨w,sw,ja⟩
      · exact p _ inL
    · refine ⟨a,by simp,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|inL
      · exact ⟨1,safeOne _,by rw [mulC,mulO]⟩
      obtain ⟨v,sv,eq⟩ := p _ inL
      exact ⟨w*v,sw.mul sv,by rw [aj,eq,mulA]⟩

theorem Bench.adj (gt : B.Strict) (p : Pick B S y) (len : l.length = S.length)
    (many : 2 ≤ S.length) (i : A) (hi : i ∈ S) :
    ∃ j ∈ S, i ≠ j ∧ Level s (H - two b i j) (B.S i (y i) * B.S j (y j)) := by
  have only := p.only (by omega)
  let f := fun j => powZ s.z s.m (two b i j) * B.S j (y j)
  have len' := List.length_erase_of_mem hi
  obtain ⟨j,hj,small⟩ := lastVal (s:=s) s.e B.top f (S.erase i) (by intro nil; rw [nil] at len'; simp at len'; omega)
  obtain ⟨ji,js⟩ := p.nd.mem_erase_iff.mp hj
  refine ⟨j,js,Ne.symm ji,?_⟩
  have sf : Level s 0 (f j) :=
    ((lvl_scale s _).down (show (0:Int) ≤ two b i j by omega)).times (B.safe gt _ _)
  let v := fun u => f j * B.S i u
  have sv (x) : Level s 0 (v x) := sf.times (B.safe gt i x)
  have pi := p.piv _ hi
  have key : Level s H (v (y i)) := by
    apply B.starTest pi v (scalePerp (B.starKill i) _) sv (Int.le_refl _)
    intro z zi solo k ki diff pk
    let w := fun a => B.mix i v (y i) a (z a)
    have safe (a) : Level s 0 (w a) := B.mixSafe pi sv a _
    have tail : Level s H (w k) := B.mixTail pi v ki diff
    change Level s H (T z * prod w al)
    by_cases same : ∀ a, a ≠ i → a ≠ k → z a = y i
    · have pair := B.double gt only pi ki z zi pk same
      have live : k ∈ S := (p.ord k).mpr ((only k _ pk) ▸ pk.1)
      rw [only k _ pk] at pair
      obtain ⟨u,su,eq⟩ := small k (p.nd.mem_erase_iff.mpr ⟨ki,live⟩)
      have pay : Level s 0 (T z * f k) := by
        rw [swap,lvl_shift]
        exact pair.down (by omega)
      have transfer : Level s 0 (T z * f j) := by
        rw [eq,swap]
        exact pay.left (s.safe su)
      obtain ⟨rest,nr,mem,split⟩ := isolate (K:=K) al B.sh.nd i (B.sh.all i)
      have tk : k ∈ rest := (mem k).mpr ⟨B.sh.all k,ki⟩
      obtain ⟨rem,_,_,split'⟩ := isolate (K:=K) rest nr k tk
      have wi : w i = f j := by simp [w,Bench.mix,v,zi,B.starUnit,mulO]
      rw [split,wi,← mulA,split']
      exact (tail.times (levelProd _ _ (fun a _ => safe a))).left transfer
    · obtain ⟨a,na⟩ := Classical.not_forall.mp same
      have ai : a ≠ i := fun e => na (fun u => False.elim (u e))
      have ak : a ≠ k := fun e => na (fun _ u => False.elim (u e))
      have da : z a ≠ y i := fun e => na (fun _ _ => e)
      have both := levelTwo B.sh.nd B.sh.all w safe a k ak (B.mixTail pi v ai da) tail
      obtain ⟨r,hr,away⟩ := solo
      have ri : r = i := Classical.byContradiction fun ne => away i (Ne.symm ne) zi
      subst r
      exact ((B.gridOne z i zi away).mul both).down (by have := gt _ _ pi; omega)
  dsimp only [v,f] at key
  rw [mulA,mulC (B.S j _),lvl_shift] at key
  exact key

end Layer
