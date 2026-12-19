import StarBase

/-! The product pairing annihilates a sum of slices when it annihilates
each separated factor on the corresponding axis. -/
namespace Star
open Diagonal Diagonal.Laws Bands
open scoped Classical
variable {A X K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]

omit [Sub K] [OfNat K 1] [Laws K] in
theorem obtainPieces {s : Nat} {T : Tensor A X K} (h : Uses s T) :
    ∃ bs : List (Piece A X K), bs.length = s ∧ Represents bs T := by
  induction h with
  | nil => exact ⟨[], rfl, fun _ => rfl⟩
  | cons a f g away _ ih =>
    obtain ⟨bs, len, rep⟩ := ih
    refine ⟨⟨a, f, g, away⟩ :: bs, by rw [List.length_cons, len], ?_⟩
    intro x
    exact congrArg (fun v => f (x a) * g x + v) (rep x)

private theorem pairPerm {P : Type} (f : P → K) {xs ys : List P} (perm : xs.Perm ys) :
    total f xs = total f ys := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => rw [total, total, ih]
  | swap x y _ => rw [total, total, total, total, ← addA, addC (f y), addA]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Remove one complete fiber at a time. This also handles an empty label list. -/
private theorem pairFiber (i : A) (xl : List X) (xn : xl.Nodup) (xa : ∀ j, j ∈ xl)
    (ys : List (A → X)) (ny : ys.Nodup) (ay : ∀ y, y ∈ ys)
    (f : X → K) (zero : total f xl = 0) (g : Tensor A X K) (away : Away i g) :
    total (fun y => f (y i) * g y) ys = 0 := by
  let same (y z : A → X) := ∀ j, j ≠ i → z j = y j
  let F (y : A → X) := f (y i) * g y
  have fiber (y : A → X) (l : List (A → X)) (xs : List X) :
      total F (xs.map (put y i) ++ l) = g y * total f xs + total F l := by
    induction xs with
    | nil => rw [List.map_nil, List.nil_append, total, mulZ, addC, addZ]
    | cons p ps ih =>
      have fix : F (put y i p) = g y * f p := by
        have rest : g (put y i p) = g y := away _ _ (fun _ ne => if_neg ne)
        dsimp only [F]
        rw [rest, show put y i p i = p from if_pos rfl, mulC]
      rw [List.map_cons, List.cons_append, total, fix, ih, total, dist, addA]
  suffices step : ∀ k : Nat, ∀ l : List (A → X), l.length ≤ k → l.Nodup →
      (∀ y ∈ l, ∀ z, same y z → z ∈ l) → total F l = 0 from
    step _ ys (Nat.le_refl _) ny (fun _ _ z _ => ay z)
  intro k
  induction k with
  | zero =>
    intro l len _ _
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero len)]
    rfl
  | succ k ih =>
    intro l len nd closed
    cases l with
    | nil => rfl
    | cons y l =>
      let block := xl.map (put y i)
      let tail := l.filter (fun z => decide (¬same y z))
      have inB (z) : z ∈ block ↔ same y z := by
        constructor
        · intro hz
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz
          exact fun _ ne => if_neg ne
        · intro eq
          refine List.mem_map.mpr ⟨z i, xa _, ?_⟩
          funext j
          by_cases e : j = i
          · subst j
            exact if_pos rfl
          · exact (if_neg e).trans (eq j e).symm
      have inT (z) : z ∈ tail ↔ z ∈ y :: l ∧ ¬same y z := by
        simp only [tail, List.mem_filter, decide_eq_true_eq, List.mem_cons]
        exact ⟨fun h => ⟨.inr h.1, h.2⟩, fun h =>
          ⟨h.1.resolve_left (fun e => h.2 (fun j _ => congrFun e j)), h.2⟩⟩
      have bt : block.Nodup := by
        apply List.pairwise_map.mpr
        exact List.Pairwise.imp (fun {p q} ne eq =>
          ne (by simpa [put] using congrFun eq i)) xn
      have tt : tail.Nodup := List.Pairwise.filter _ (List.nodup_cons.mp nd).2
      have perm : (block ++ tail).Perm (y :: l) := by
        apply Tabulate.permExt _ _ _ nd
        · intro z
          rw [List.mem_append, inB, inT]
          exact ⟨fun h => h.elim (closed y (List.mem_cons_self ..) z) And.left,
            fun hz => by
              by_cases eq : same y z
              · exact .inl eq
              · exact .inr ⟨hz, eq⟩⟩
        · exact List.pairwise_append.mpr ⟨bt, tt, fun p hp q hq e =>
            (inT q |>.mp hq).2 (e ▸ (inB p |>.mp hp))⟩
      have sub : total F tail = 0 := by
        apply ih tail (Nat.le_trans (List.length_filter_le _ l) (Nat.le_of_succ_le_succ len)) tt
        intro v hv z eq
        have mem := (inT v).mp hv
        exact (inT z).mpr ⟨closed v mem.1 z eq, fun out =>
          mem.2 (fun j ne => (eq j ne).symm.trans (out j ne))⟩
      rw [← pairPerm F perm, fiber, zero, mulZ, sub, addZ]

private theorem pairOne (al : List A) (nd : al.Nodup) (all : ∀ i, i ∈ al)
    (xl : List X) (xn : xl.Nodup) (xa : ∀ j, j ∈ xl)
    (ys : List (A → X)) (ny : ys.Nodup) (ay : ∀ y, y ∈ ys)
    (w : A → X → K) (p : Piece A X K)
    (kill : total (fun j => w p.axis j * p.first j) xl = 0) :
    pairing al ys p.value w = 0 := by
  obtain ⟨rest, _, mem, split⟩ := isolate (K:=K) al nd p.axis (all _)
  let g (y : A → X) := p.rest y * prod (fun i => w i (y i)) rest
  have away : Away p.axis g := by
    intro y z eq
    dsimp only [g]
    rw [p.away y z eq]
    exact congrArg _ (prod_congr rest _ _ (fun i hi =>
      congrArg (w i) (eq i ((mem i).mp hi).2)))
  have expand : (fun y => p.value y * prod (fun i => w i (y i)) al) =
      fun y => (w p.axis (y p.axis) * p.first (y p.axis)) * g y := by
    funext y
    dsimp only [Piece.value, g]
    rw [split, Diagonal.swap, mulA, mulA]
  unfold pairing
  rw [expand]
  exact pairFiber p.axis xl xn xa ys ny ay _ kill g away

theorem vanishes {bs : List (Piece A X K)} {T : Tensor A X K} (rep : Represents bs T)
    (al : List A) (nd : al.Nodup) (all : ∀ i, i ∈ al)
    (xl : List X) (xn : xl.Nodup) (xa : ∀ j, j ∈ xl)
    (ys : List (A → X)) (ny : ys.Nodup) (ay : ∀ y, y ∈ ys)
    (w : A → X → K) (kill : ∀ i, Perp xl (factors bs i) (w i)) :
    pairing al ys T w = 0 := by
  have each (p : Piece A X K) (hp : p ∈ bs) : pairing al ys p.value w = 0 := by
    apply pairOne al nd all xl xn xa ys ny ay
    exact kill p.axis p.first (List.mem_map.mpr
      ⟨p, List.mem_filter.mpr ⟨hp, by simp⟩, rfl⟩)
  rw [funext rep]
  clear rep kill
  induction bs with
  | nil =>
    unfold pairing
    simp only [total, mulC (0 : K), mulZ, total_zero]
  | cons p ps ih =>
    have head := each p (List.mem_cons_self ..)
    have tail := ih (fun q hq => each q (List.mem_cons_of_mem _ hq))
    unfold pairing at head tail ⊢
    have right (a b c : K) : (a+b)*c = a*c+b*c := by
      rw [mulC, dist, mulC c a, mulC c b]
    simp only [total, right, total_add, head, tail, addZ]

end Star
