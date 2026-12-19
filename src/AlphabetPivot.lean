import LayerSize

/-! A full-alphabet perturbation disappears whenever all the test rows
vanish on the same letter. Two such tests, centred first at an ordinary
letter and then at the distinguished one, bound the inverse pivot. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {s : Scale K} {b : Budget A} {H : Int} {c : X} {T : Tensor A X K}
variable {l : List X} {al : List A} {bs : List (Piece A X K)}
variable {i j : A} {t u : X}

theorem totalSub (f g : X → K) (L : List X) :
    total (fun i => f i - g i) L = total f L - total g L := by
  induction L with
  | nil => rw [total,total,total,subS]
  | cons t L ih => rw [total,total,total,ih,cross]

theorem subPerp {f g : X → K} {fs : List (X → K)}
    (u : Perp l fs f) (v : Perp l fs g) : Perp l fs (fun x => f x - g x) := by
  intro t ht
  have step (x) : (f x - g x)*t x = f x*t x - g x*t x := by
    rw [mulC _ (t x),distS,mulC (t x),mulC (t x)]
  simp only [step,totalSub,u _ ht,v _ ht,subS]

variable (B : Bench s b H c T bs l al)
variable (off : ∀ v, ∀ i j, v i ≠ v j → ¬ (∀ x, ∃ k, v k = x) → Level s H (T v))

/-- Choose a normalized row with an ordinary coefficient outside the error
ideal. Either that coefficient or the distinguished coefficient is one. -/
theorem alphabetNorm {i : A} {x : X} (xc : x ≠ c) (bad : ¬ Level s H (B.S i x)) :
    ∃ q : K, ∃ t, B.piv i t ∧ (∀ y, Level s 0 (q * B.S i y)) ∧
      (¬ Level s H (q * B.S i t)) ∧ (q = 1 ∨ q * B.S i t = 1) := by
  obtain ⟨q,⟨t,unit⟩,safe⟩ := B.normal i
  by_cases tc : t = c
  · rw [tc,B.starUnit,mulO] at unit
    exact ⟨q,x,⟨xc,fun f => bad (by rw [B.inactive f]; exact s.zero _)⟩,
      safe,by rwa [unit,mulC 1,mulO],.inl unit⟩
  have p : B.piv i t := ⟨tc,fun f => by rw [B.inactive f,mulZ] at unit; exact Laws.ne unit.symm⟩
  exact ⟨q,t,p,safe,fun h => (unit ▸ h : Level s H 1).proper B.pos,.inr unit⟩

include B off in
/-- Every full-alphabet word of nonzero contraction weight has y i = c.
No other pivot belonging to i can then occur in that word. -/
theorem lowRow {i : A} {t : X} (p : B.piv i t) (v : X → K)
    (kill : Perp (c::l) (factors bs i) v) (safe : ∀ x, Level s 0 (v x))
    (low : ¬ Level s H (v t)) :
    (∃ j u, j ≠ i ∧ B.piv j u) ∧ ∀ x, B.piv i x → x = t := by
  apply Classical.byContradiction
  intro no
  apply low
  apply B.starTest p v kill safe (Int.le_refl H)
  intro y yi _ j ji _ pj
  by_cases z : prod (fun k => B.mix i v t k (y k)) al = 0
  · rw [z,mulZ]; exact s.zero _
  have miss : ¬ (∀ x, ∃ k, y k = x) := by
    intro all
    refine no ⟨⟨j,_,ji,pj⟩,?_⟩
    intro x px
    obtain ⟨k,rfl⟩ := all x
    have ki : k ≠ i := fun e => px.1 (e ▸ yi)
    have nz := liveFactor B.sh.nd _ z k (B.sh.all k)
    rw [Bench.mix,if_neg ki] at nz
    exact Classical.byContradiction fun ne =>
      ki (B.unique (B.hit (List.mem_cons_of_mem _ (B.other p k ki)) ne nz) px)
  exact (off y j i (fun e => pj.1 (e.trans yi)) miss).times
    (levelProd _ _ (fun k _ => B.mixSafe p safe k _))

include B off in
theorem Bench.alphabetLow {i : A} {x : X} (xc : x ≠ c) (bad : ¬ Level s H (B.S i x)) :
    ∃ t, B.piv i t ∧ (∃ j u, j ≠ i ∧ B.piv j u) ∧
      (¬ Level s H (B.S i t)) ∧ ∀ u, B.piv i u → u = t := by
  obtain ⟨u,t,p,safe,low,_⟩ := alphabetNorm B xc bad
  obtain ⟨other,only⟩ := lowRow B off p _ (scalePerp (B.starKill i) u) safe low
  have reg : Level s 0 u := by simpa only [B.starUnit,mulO] using safe c
  exact ⟨t,p,other,fun hi => low (hi.left reg),only⟩

include off in
/-- The row on axis j is cleared at u. All the other rows already vanish
there because u is a pivot only on j. A third axis controls the remaining
constant words. -/
theorem alphabetMask (ji : j ≠ i) (p : B.piv j u)
    {q : K} (safe : ∀ x, Level s 0 (q * B.S i x))
    (a : X) (free : ∀ k, k ≠ i → a = c ∨ a ∈ (B.fr k).free)
    (tail : ∀ k, k ≠ i → ∀ x, x ≠ a → Level s H (B.R k a x))
    (z : X → K) (kill : Perp (c::l) (factors bs j) z)
    (reg : ∀ x, Level s 0 (z x)) (unit : z a = 1) (cut : z u = 0) :
    Level s H (q * B.S i a) := by
  have ua : u ≠ a := fun e => (free j ji).elim (fun f => p.1 (e.trans f))
    (fun f => p.2 (e.symm ▸ f))
  let w := fun k => if k = i then (fun x => q * B.S i x) else if k = j then z else B.R k a
  have wi : w i = fun x => q * B.S i x := by simp [w]
  have wk (k) (ki : k ≠ i) (kj : k ≠ j) : w k = B.R k a := by simp [w,ki,kj]
  have row (k) : Perp (c::l) (factors bs k) (w k) ∧ (∀ x, Level s 0 (w k x)) ∧
      w k u = 0 ∧ (k ≠ i → w k a = 1) := by
    by_cases ki : k = i
    · subst k; rw [wi]
      exact ⟨scalePerp (B.starKill i) q,safe,by simp only [B.inactive (B.other p i (Ne.symm ji)),mulZ],
        fun n => False.elim (n rfl)⟩
    by_cases kj : k = j
    · subst k; simp only [w,if_neg ji,if_pos rfl]
      exact ⟨kill,reg,cut,fun _ => unit⟩
    rw [wk k ki kj]
    have mem := List.mem_cons.mpr (free k ki)
    have one : B.R k a a = 1 := by rw [Bench.R,(B.fr k).coeff _ mem _ mem,if_pos rfl]
    refine ⟨?_,?_,?_,fun _ => one⟩
    · rcases free k ki with e|f
      · rw [e]; exact B.starKill k
      · exact (B.fr k).kill _ f
    · intro x
      by_cases e : x = a
      · rw [e,one]; exact s.one
      exact (tail k ki x e).down (Int.le_of_lt B.pos)
    · rw [Bench.R,(B.fr k).coeff _ mem _ (List.mem_cons_of_mem _ (B.other p k kj)),if_neg ua]
  have bounded (k) := (row k).2.1
  obtain ⟨k,ki,kj⟩ := B.sh.axes i j
  have main := B.onDiagonal w (fun r => (row r).1) bounded a (g:=H)
    (fun x xa => ⟨k,by rw [wk k ki kj]; exact tail k ki x xa⟩) (by
      intro v l r diff live
      have miss : ¬ (∀ x, ∃ h, v h = x) := by
        intro all
        obtain ⟨h,hh⟩ := all u
        exact live h (by rw [hh,(row h).2.2.1])
      exact (off v l r diff miss).times (levelProd _ _ (fun h _ => bounded h _)))
  rwa [prodSingle al B.sh.nd B.sh.all (fun k => w k a) i (fun k => (row k).2.2.2),wi] at main

include off in
/-- Normalize the entire auxiliary star row before comparing any entries.
A safe subtraction clearing the ordinary row contradicts the test at t.
Thus every normalized ordinary entry is bounded by the corresponding tail,
and the normalizing unit can only occur at c. -/
theorem alphabetRatio (p : B.piv i t)
    {q : K} (safe : ∀ x, Level s 0 (q * B.S i x))
    (bad : ¬ Level s H (q * B.S i t)) (ji : j ≠ i) :
    ∀ u, B.piv j u → ∃ r, Level s 0 r ∧ B.S j u = r * B.R j t u := by
  have ft := B.other p j ji
  obtain ⟨a,⟨x,hx⟩,bound⟩ := B.normal j
  have ratio (u) (pu : B.piv j u) :
      ∃ r, Level s 0 r ∧ a * B.S j u = r * B.R j t u := by
    obtain ⟨F,n,ef,r,sr,alt⟩ := comparable s.e (B.R j t u) (a * B.S j u)
    rw [B.top F n ef] at sr
    have hr := s.safe sr
    rcases alt with h|h
    · exact ⟨r,hr,h⟩
    apply False.elim ∘ bad
    apply alphabetMask B off ji pu safe t (fun k ki => .inr (B.other p k ki))
      (fun k ki => B.tail (B.other p k ki))
      (fun y => B.R j t y - r * (a * B.S j y))
    · exact subPerp ((B.fr j).kill _ ft) (scalePerp (scalePerp (B.starKill j) a) r)
    · exact fun y => (B.reg ft y).sub (hr.times (bound y))
    · rw [B.unit ft,B.inactive ft,mulZ,mulZ,subZ]
    · rw [h,subS]
  have xc : x = c := by
    apply Classical.byContradiction
    intro ne
    have px : B.piv j x := ⟨ne,fun f => by rw [B.inactive f,mulZ] at hx; exact Laws.ne hx.symm⟩
    obtain ⟨r,hr,eq⟩ := ratio x px
    have small := (B.tail ft x (fun e => px.2 (e.symm ▸ ft))).left hr
    rw [← eq,hx] at small
    exact small.proper B.pos
  rw [xc,B.starUnit,mulO] at hx
  subst a
  simpa only [mulC (1:K),mulO] using ratio

/-- A unique pivot outside the error level has inverse at the full error
level whenever a second direction carries a pivot. -/
theorem Bench.alphabetFlip (B : Bench s b H c T bs l al)
    (off : ∀ v, ∀ i j, v i ≠ v j → ¬ (∀ x, ∃ k, v k = x) → Level s H (T v))
    {i : A} {t : X} (p : B.piv i t) (other : ∃ j u, j ≠ i ∧ B.piv j u)
    (bad : ¬ Level s H (B.S i t)) (only : ∀ x, B.piv i x → x = t) :
    ∃ q : K, q * B.S i t = 1 ∧ Level s H q := by
  obtain ⟨q,x,px,safe,high,unit⟩ := alphabetNorm B p.1 bad
  rw [only x px] at high unit
  have ratio {k} (ki : k ≠ i) := alphabetRatio B off p safe high ki
  have tail (k) (ki : k ≠ i) (y) (yc : y ≠ c) : Level s H (B.S k y) := by
    by_cases zero : B.S k y = 0
    · rw [zero]; exact s.zero _
    have py : B.piv k y := B.hit (by simp) yc zero
    obtain ⟨r,hr,eq⟩ := ratio ki y py
    have ft := B.other p k ki
    rw [eq]
    exact (B.tail ft y (fun e => py.2 (e.symm ▸ ft))).left hr
  obtain ⟨j,u,ji,pu⟩ := other
  obtain ⟨r,hr,eq⟩ := ratio ji u pu
  have ft := B.other p j ji
  have low : Level s H (q * B.S i c) := by
    apply alphabetMask B off ji pu safe c (fun _ _ => .inl rfl) tail
      (fun y => B.S j y - r * B.R j t y)
    · exact subPerp (B.starKill j) (scalePerp ((B.fr j).kill _ ft) r)
    · intro y
      apply Level.sub _ (hr.times (B.reg ft y))
      by_cases yc : y = c
      · rw [yc,B.starUnit]; exact s.one
      · exact (tail j ji y yc).down (Int.le_of_lt B.pos)
    · rw [B.starUnit,Bench.R,(B.fr j).coeff _ (List.mem_cons_of_mem c ft)
        _ (by simp),if_neg (Ne.symm p.1),mulZ,subZ]
    · rw [eq,subS]
  rw [B.starUnit,mulO] at low
  exact ⟨q,unit.resolve_left (fun e => (e ▸ low : Level s H 1).proper B.pos),low⟩

end Layer
