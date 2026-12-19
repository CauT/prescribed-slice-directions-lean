import LayerLevel
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat}
structure Bench (s : Scale K) (b : Budget A) (h : Int) (c : X) (T : Tensor A X K)
    (bs : List (Piece A X K)) (l : List X) (al : List A) where
  sh : Sheet bs T l c al
  fr : ∀ i, Frame s.E l c (factors bs i)
  count : ∀ i, l.length = (fr i).free.length + (factors bs i).length
  part : ∀ t, t ∈ l → ∀ i, t ∉ (fr i).free → ∀ j, j ≠ i → t ∈ (fr j).free
  top : TopRing s.E
  pos : 0 < h
  grid : ∀ y, Level s (-(b (fun i => y i ≠ c):Int)) (T y)
  diag : ∀ t, Level s h (T (fun _ => t) - 1)
  off : ∀ y, ∀ i j, y i ≠ y j → ¬ Allowed c y → Level s h (T y)

variable {s : Scale K} {b : Budget A} {h H : Int} {c : X} {T : Tensor A X K}
variable {l : List X} {al : List A} {bs : List (Piece A X K)}
variable (B : Bench s b h c T bs l al)

def Bench.piv (i : A) (t : X) := t ≠ c ∧ t ∉ (B.fr i).free
def Bench.R (i : A) (t : X) := (B.fr i).row t
def Bench.S (i : A) := B.R i c

include B in
omit [Laws K] in
theorem Bench.mem {t : X} (tc : t ≠ c) : t ∈ l :=
  (List.mem_cons.mp (B.sh.xa t)).resolve_left tc

omit [Laws K] in
theorem Bench.other {i : A} {t : X} (p : B.piv i t) (j : A) (ne : j ≠ i) :
    t ∈ (B.fr j).free := B.part t (B.mem p.1) i p.2 j ne

omit [Laws K] in
theorem Bench.unique {i j : A} {t : X} (p : B.piv i t) (q : B.piv j t) : i = j :=
  Classical.byContradiction fun ne => p.2 (B.other q i ne)

omit [Laws K] in
theorem Bench.reg {i : A} {t : X} (ft : t ∈ (B.fr i).free) (x : X) :
    Level s 0 (B.R i t x) :=
  s.safe ((B.fr i).safe _ ft _ (B.sh.xa x))

omit [Laws K] in
theorem Bench.unit {i : A} {t : X} (ft : t ∈ (B.fr i).free) : B.R i t t = 1 := by
  have f := List.mem_cons_of_mem c ft
  rw [Bench.R,(B.fr i).coeff t f _ f, if_pos rfl]

omit [Laws K] in
theorem Bench.starUnit (i : A) : B.S i c = 1 := by
  rw [Bench.S,Bench.R,(B.fr i).coeff c (by simp) c (by simp),if_pos rfl]

omit [Laws K] in
theorem Bench.hit {i : A} {t x : X} (ft : t ∈ c :: (B.fr i).free)
    (ne : x ≠ t) (live : B.R i t x ≠ 0) : B.piv i x := by
  have no (hx : x ∈ c :: (B.fr i).free) : False :=
    live (((B.fr i).coeff t ft x hx).trans (if_neg ne))
  exact ⟨fun eq => no (List.mem_cons.mpr (.inl eq)),
    fun hx => no (List.mem_cons_of_mem _ hx)⟩

omit [Laws K] in
theorem Bench.starKill (i : A) : Perp (c::l) (factors bs i) (B.S i) :=
  (B.fr i).extra (B.count i)

omit [Laws K] in
theorem Bench.inactive {i : A} {t : X} (ft : t ∈ (B.fr i).free) : B.S i t = 0 := by
  have tc : t ≠ c := fun e => (List.nodup_cons.mp B.sh.xn).1 (e ▸ (B.fr i).sub t ft)
  rw [Bench.S,Bench.R,(B.fr i).coeff _ (by simp) t (List.mem_cons_of_mem _ ft),if_neg tc]

include B in
theorem Bench.test (w : A → X → K)
    (kill : ∀ i, Perp (c::l) (factors bs i) (w i)) (t : A → X) (g : Int)
    (rest : ∀ y, y ≠ t → (∀ i, w i (y i) ≠ 0) →
      Level s g (T y * prod (fun i => w i (y i)) al)) :
    Level s g (T t * prod (fun i => w i (t i)) al) := by
  apply levelTest B.sh w kill
  intro y ne
  by_cases live : prod (fun i => w i (y i)) al = 0
  · rw [live,mulZ]; exact s.zero _
  exact rest y ne fun i => liveFactor B.sh.nd _ live i (B.sh.all i)

/-- The corrected diagonal is a unit, so it costs no precision. -/
theorem Bench.readDiagonal (B : Bench s b H c T bs l al) {x : X} {q : K} {g : Int}
    (main : Level s g (T (fun _ => x) * q)) : Level s g q := by
  have nz : T (fun _ => x) ≠ 0 := by
    intro dead
    have bad := (s.zero H).sub (B.diag x)
    rw [dead,peel] at bad
    exact bad.proper B.pos
  obtain ⟨v,hv⟩ := divide _ 1 nz
  have done := main.left (unit_safe B.top (lvl_noise (B.diag x) B.pos) hv.symm)
  rwa [← mulA,← hv,mulC 1,mulO] at done

include B in
theorem Bench.diagSafe (x : X) : Level s 0 (T (fun _ => x)) := by
  simpa only [subAdd] using ((B.diag x).down (Int.le_of_lt B.pos)).add s.one

include B in
theorem Bench.onDiagonal (w : A → X → K)
    (kill : ∀ i, Perp (c::l) (factors bs i) (w i)) (safe : ∀ i x, Level s 0 (w i x))
    (t : X) {g : Int}
    (others : ∀ x, x ≠ t → ∃ i, Level s g (w i x))
    (outside : ∀ y i j, y i ≠ y j → (∀ i, w i (y i) ≠ 0) →
      Level s g (T y * prod (fun i => w i (y i)) al)) :
    Level s g (prod (fun i => w i t) al) := by
  apply B.readDiagonal (x:=t)
  apply B.test w kill
  intro y ne live
  obtain ⟨u⟩ := B.sh.first
  by_cases same : ∀ i, y i = y u
  · obtain ⟨i,hi⟩ := others (y u) (fun eq => ne (funext fun j => (same j).trans eq))
    rw [show y = fun _ => y u from funext same]
    exact (levelAt B.sh.nd B.sh.all _ (fun j => safe j (y u)) i hi).left (B.diagSafe _)
  obtain ⟨i,diff⟩ := Classical.not_forall.mp same
  exact outside y i u diff live

include B in
theorem Bench.diagonalTest (w : A → X → K)
    (kill : ∀ i, Perp (c::l) (factors bs i) (w i)) (safe : ∀ i x, Level s 0 (w i x))
    (t : X) {g : Int} (le : g ≤ h)
    (others : ∀ x, x ≠ t → ∃ i, Level s g (w i x))
    (outside : ∀ y, y ≠ (fun _ => t) → Allowed c y → (∀ i, w i (y i) ≠ 0) →
      Level s g (T y * prod (fun i => w i (y i)) al)) :
    Level s g (prod (fun i => w i t) al) := by
  apply B.onDiagonal w kill safe t others
  intro y i j ne live
  by_cases allow : Allowed c y
  · exact outside y (fun e => ne (by rw [e])) allow live
  exact ((B.off y i j ne allow).down le).times (levelProd _ _ (fun k _ => safe k _))

noncomputable def Bench.mix (i : A) (v : X → K) (t : X) (j : A) :=
  if j = i then v else B.R j t

variable {i : A} {t : X}

omit [Laws K] in
theorem Bench.mixSafe (p : B.piv i t) {v : X → K} (safe : ∀ x, Level s 0 (v x))
    (j : A) (x : X) : Level s 0 (B.mix i v t j x) := by
  unfold Bench.mix
  split
  · exact safe x
  · next ne => exact B.reg (B.other p j ne) x

omit [Laws K] in
theorem Bench.mixKill (p : B.piv i t) {v : X → K} (kill : Perp (c::l) (factors bs i) v)
    (j : A) : Perp (c::l) (factors bs j) (B.mix i v t j) := by
  unfold Bench.mix
  by_cases eq : j = i
  · subst j; rwa [if_pos rfl]
  · rw [if_neg eq]; exact (B.fr j).kill t (B.other p j eq)

theorem Bench.mixProd (p : B.piv i t) (v : X → K) :
    prod (fun j => B.mix i v t j t) al = v t := by
  rw [prodSingle al B.sh.nd B.sh.all (fun j => B.mix i v t j t) i (fun j ne => by
    simp only [Bench.mix,if_neg ne]; exact B.unit (B.other p j ne))]
  simp [Bench.mix]

theorem Bench.tail (ft : t ∈ (B.fr i).free) (x : X) (ne : x ≠ t) : Level s h (B.R i t x) := by
  by_cases z : B.R i t x = 0
  · rw [z]; exact s.zero _
  have p := B.hit (List.mem_cons_of_mem _ ft) ne z
  rw [← B.mixProd p (B.R i t)]
  apply B.diagonalTest _ (B.mixKill p ((B.fr i).kill _ ft)) (B.mixSafe p (B.reg ft)) x (Int.le_refl _)
  · intro y diff
    obtain ⟨j,ji,_⟩ := B.sh.axes i i
    obtain ⟨k,ki,kj⟩ := B.sh.axes i j
    by_cases cut : B.R j x y = 0
    · exact ⟨j,by rw [Bench.mix,if_neg ji,cut]; exact s.zero _⟩
    have pivot := B.hit (List.mem_cons_of_mem _ (B.other p j ji)) diff cut
    refine ⟨k,?_⟩
    rw [Bench.mix,if_neg ki,Bench.R,(B.fr k).coeff _ (List.mem_cons_of_mem _ (B.other p k ki))
      _ (List.mem_cons_of_mem _ (B.other pivot k kj)),if_neg diff]
    exact s.zero _
  · rintro y _ ⟨⟨j,hj⟩,_⟩ live
    have nz := live j
    rw [hj,Bench.mix] at nz
    by_cases eq : j = i
    · rw [if_pos eq] at nz
      exact False.elim ((B.hit (List.mem_cons_of_mem _ ft)
        (fun (e : c = t) => (List.nodup_cons.mp B.sh.xn).1 (e.symm ▸ (B.fr i).sub _ ft)) nz).1 rfl)
    · rw [if_neg eq] at nz
      exact False.elim ((B.hit (List.mem_cons_of_mem _ (B.other p j eq)) (Ne.symm p.1) nz).1 rfl)

theorem Bench.mixTail (p : B.piv i t) (v : X → K) {j : A} (ne : j ≠ i)
    {x : X} (diff : x ≠ t) : Level s h (B.mix i v t j x) := by
  rw [Bench.mix,if_neg ne]
  exact B.tail (B.other p j ne) x diff

/-- In the test with just one star row, every nonzero allowed
off-diagonal contribution needs at least one changed ordinary column. -/
theorem Bench.starTest (p : B.piv i t) (v : X → K)
    (kill : Perp (c::l) (factors bs i) v) (safe : ∀ x, Level s 0 (v x))
    {g : Int} (le : g ≤ h)
    (pay : ∀ y, y i = c → Solo c y → ∀ j, j ≠ i → y j ≠ t → B.piv j (y j) →
      Level s g (T y * prod (fun k => B.mix i v t k (y k)) al)) :
    Level s g (v t) := by
  rw [← B.mixProd p v]
  apply B.diagonalTest _ (B.mixKill p kill) (B.mixSafe p safe) t le
  · intro x diff
    obtain ⟨j,ne,_⟩ := B.sh.axes i i
    exact ⟨j,(B.mixTail p v ne diff).down le⟩
  intro y _ ok live
  have pivot (j : A) (ne : j ≠ i) (diff : y j ≠ t) : B.piv j (y j) := by
    have nz := live j
    rw [Bench.mix,if_neg ne] at nz
    exact B.hit (List.mem_cons_of_mem _ (B.other p j ne)) diff nz
  have ordinary (j : A) (ne : j ≠ i) : y j ≠ c :=
    fun e => (pivot j ne (fun r => p.1 (r.symm.trans e))).1 e
  obtain ⟨u,hu⟩ := ok.1
  have eq : u = i := Classical.byContradiction (fun ne => ordinary _ ne hu)
  subst u
  obtain ⟨j,bad⟩ := Classical.not_forall.mp (ok.2 i hu t p.1)
  have ne : j ≠ i := fun e => bad (fun d => False.elim (d e))
  have diff : y j ≠ t := fun e => bad (fun _ => e)
  exact pay y hu ⟨i,hu,ordinary⟩ j ne diff (pivot j ne diff)

end Layer
