import StarBase

/-! Successive row elimination on ordinary labels.  The distinguished
label is retained even when a new ordinary pivot is removed. -/
namespace Star
open Diagonal Diagonal.Laws Bands
open scoped Classical
variable {A X K : Type}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {E F : K → Prop} {l : List X} {c : X} {fs : List (X → K)}

private theorem frameDot (u v f : X → K) (a : K) (xs : List X) :
    total (fun j => (u j - a * v j) * f j) xs =
      total (fun j => u j * f j) xs - a * total (fun j => v j * f j) xs := by
  induction xs with
  | nil => rw [total, total, total, mulZ, subZ]
  | cons j xs ih =>
    have step : (u j - a * v j) * f j = u j * f j - a * (v j * f j) := by
      rw [mulC _ (f j), distS, mulC (f j) (u j), mulC (f j) (a * v j), mulA]
    simp only [total, ih, step, dist, cross]

theorem scalePerp {v : X → K} (hw : Perp l fs v) (a : K) :
    Perp l fs (fun x => a * v x) := by
  intro f mem
  have scale (ys : List X) : total (fun j => a * v j * f j) ys =
      a * total (fun j => v j * f j) ys := by
    induction ys with
    | nil => rw [total, total, mulZ]
    | cons j ys ih => rw [total, total, ih, dist, mulA]
  rw [scale, hw _ mem, mulZ]

def Frame.lift (t : Frame E l c fs) (ef : Extends E F) : Frame F l c fs :=
  { t with safe := fun x hx j hj => ef.2 _ (t.safe x hx j hj) }

/-- Put the free row t into the pivot set in place of u. Normalizing the
t row at u, then clearing that column in the remaining rows, preserves
annihilation even on the star row (when the original frame is tight). -/
theorem exchange (e : Noise E) (f : Frame E l c fs) (hc : c ∉ l)
    (t u : X) (ht : t ∈ f.free) (hu : u ∈ l) (pu : u ∉ f.free)
    (a : K) (sa : Safe E a) (inv : a * f.row t u = 1) :
    ∃ g : Frame E l c fs, ∀ j, j ∈ g.free ↔ j = u ∨ j ≠ t ∧ j ∈ f.free := by
  let xs := u :: f.free.erase t
  let v := fun j => a * f.row t j
  let row := fun x j => if x = u then v j else f.row x j - f.row x u * v j
  have mem (j : X) : j ∈ xs ↔ j = u ∨ j ≠ t ∧ j ∈ f.free := by
    rw [show xs = u :: f.free.erase t from rfl, List.mem_cons, f.nd.mem_erase_iff]
  have old (j : X) (hj : j ∈ c :: xs) (ne : j ≠ u) : j ∈ c :: f.free ∧ j ≠ t := by
    rcases List.mem_cons.mp hj with rfl|h
    · exact ⟨List.mem_cons_self .., fun eq => hc (eq.symm ▸ f.sub t ht)⟩
    · obtain ⟨diff,hm⟩ := ((mem j).mp h).resolve_left ne
      exact ⟨List.mem_cons_of_mem _ hm,diff⟩
  have vu : v u = 1 := inv
  have vk : Perp (c :: l) fs v := scalePerp (f.kill t ht) a
  have perp (x) (old : x ≠ u → Perp (c::l) fs (f.row x)) : Perp (c::l) fs (row x) := by
    by_cases ex : x = u
    · simpa only [row,if_pos ex] using vk
    intro g hg
    simp only [row,if_neg ex]
    rw [frameDot, old ex g hg, vk g hg, mulZ, subS]
  have len : xs.length = f.free.length := by
    have pos := List.length_pos_of_mem ht
    rw [show xs = u :: f.free.erase t from rfl, List.length_cons, List.length_erase_of_mem ht]
    omega
  refine ⟨⟨xs,List.nodup_cons.mpr ⟨fun h => pu (List.mem_of_mem_erase h),f.nd.erase _⟩,
    ?_, by rw [len]; exact f.count, row, ?_, ?_, ?_, ?_⟩,mem⟩
  · intro x hx
    rcases (mem x).mp hx with rfl|h
    · exact hu
    · exact f.sub x h.2
  · intro x hx j hj
    by_cases ju : j = u
    · subst j
      by_cases xu : x = u
      · subst x
        simp only [row, if_true,vu]
      · rw [show row x u = _ from if_neg xu,vu,mulO,subS,if_neg (Ne.symm xu)]
    obtain ⟨jm,jt⟩ := old j hj ju
    have vz : v j = 0 := by
      dsimp only [v]
      rw [f.coeff _ (List.mem_cons_of_mem c ht) _ jm,if_neg jt,mulZ]
    by_cases xu : x = u
    · subst x
      simp only [row,if_true,vz,if_neg ju]
    · simp only [row,if_neg xu,vz,mulZ,subZ,f.coeff x (old x hx xu).1 _ jm]
  · intro x hx j hj
    have vs : Safe E (v j) := sa.mul (f.safe _ ht _ hj)
    by_cases xu : x = u
    · simpa only [row,if_pos xu] using vs
    have fm := (((mem x).mp hx).resolve_left xu).2
    exact (show row x j = _ from if_neg xu).symm ▸ safeSub e (f.safe x fm _ hj)
      ((f.safe x fm u (List.mem_cons_of_mem c hu)).mul vs)
  · exact fun x hx => perp x fun ne => f.kill x (((mem x).mp hx).resolve_left ne).2
  · exact fun tight => perp c fun _ => f.extra (by rwa [len] at tight)

-- One row operation eliminates the new functional. The coefficient at
-- c need not be safe, since c is never used as the pivot.
private theorem frameStep (e : Noise E) (hc : c ∉ l) (t : Frame E l c fs)
    (f : X → K) : ∃ F, Noise F ∧ Extends E F ∧ Nonempty (Frame F l c (f :: fs)) := by
  let g := fun x => total (fun j => t.row x j * f j) (c :: l)
  have size := t.count
  by_cases zero : ∀ x, x ∈ t.free → g x = 0
  · refine ⟨E, e, .refl _, ⟨⟨t.free, t.nd, t.sub, ?_, t.row, t.coeff, t.safe, ?_, ?_⟩⟩⟩
    · rw [List.length_cons]
      omega
    · intro x hx u hu
      rcases List.mem_cons.mp hu with eq | mem
      · subst u
        exact zero x hx
      · exact t.kill x hx u mem
    · intro tight
      rw [List.length_cons] at tight
      omega
  have nonempty : t.free ≠ [] := by
    intro empty
    apply zero
    intro x hx
    rw [empty] at hx
    exact False.elim (List.not_mem_nil _ hx)
  obtain ⟨G, ng, eg, p, hp, ratios⟩ := Diagonal.pivot e g t.free nonempty
  have nz : g p ≠ 0 := by
    intro h
    apply zero
    intro x hx
    obtain ⟨a, _, eq⟩ := ratios x hx
    rw [eq, h, mulZ]
  have choose (x : X) : ∃ a, (x ∈ t.free → Safe G a) ∧ g x = a * g p := by
    by_cases hx : x ∈ t.free
    · obtain ⟨a, sa, eq⟩ := ratios x hx
      exact ⟨a, fun _ => sa, eq⟩
    · obtain ⟨a, eq⟩ := divide (g p) (g x) nz
      exact ⟨a, fun h => False.elim (hx h), eq⟩
  obtain ⟨d, hd⟩ := Classical.skolem.mp choose
  let row := fun x j => t.row x j - d x * t.row p j
  have vanish (x) (old : Perp (c :: l) fs (t.row x)) :
      Perp (c :: l) (f :: fs) (row x) := by
    intro u hu
    dsimp only [row]
    rw [frameDot]
    rcases List.mem_cons.mp hu with eq | mem
    · subst u
      change g x - d x * g p = 0
      rw [(hd x).2, subS]
    · rw [old u mem, t.kill p hp u mem, mulZ, subS]
  have retain (x) (hx : x ∈ c :: t.free.erase p) : x ≠ p ∧ x ∈ c :: t.free := by
    rcases List.mem_cons.mp hx with eq | mem
    · subst x
      exact ⟨fun h => hc (h.symm ▸ t.sub p hp), List.mem_cons_self ..⟩
    · obtain ⟨ne, old⟩ := t.nd.mem_erase_iff.mp mem
      exact ⟨ne, List.mem_cons_of_mem _ old⟩
  have len : (t.free.erase p).length + (f :: fs).length = t.free.length + fs.length := by
    have pos := List.length_pos_of_mem hp
    rw [List.length_erase_of_mem hp, List.length_cons]
    omega
  refine ⟨G, ng, eg, ⟨⟨t.free.erase p, t.nd.erase _, ?_, ?_, row, ?_, ?_, ?_, ?_⟩⟩⟩
  · exact fun x hx => t.sub x (List.mem_of_mem_erase hx)
  · rw [len]
    exact size
  · intro x hx j hj
    obtain ⟨ne, mem⟩ := retain j hj
    dsimp only [row]
    rw [t.coeff x (retain x hx).2 j mem, t.coeff p (List.mem_cons_of_mem _ hp) j mem,
      if_neg ne, mulZ, subZ]
  · intro x hx j hj
    have old := List.mem_of_mem_erase hx
    exact safeSub ng (eg.2 _ (t.safe x old j hj))
      (((hd x).1 old).mul (eg.2 _ (t.safe p hp j hj)))
  · exact fun x hx => vanish x (t.kill x (List.mem_of_mem_erase hx))
  · intro tight
    exact vanish c (t.extra (tight.trans len))

theorem makeFrame {E : K → Prop} (e : Noise E) (l : List X) (nd : l.Nodup)
    (c : X) (hc : c ∉ l) (fs : List (X → K)) :
    ∃ F, Noise F ∧ Extends E F ∧ Nonempty (Frame F l c fs) := by
  induction fs with
  | nil =>
    let row := fun x j : X => if j = x then (1 : K) else 0
    have kill (x) : Perp (c :: l) [] (row x) :=
      fun f h => False.elim (List.not_mem_nil f h)
    refine ⟨E, e, .refl _, ⟨⟨l, nd, fun _ h => h, Nat.le_refl _, row,
      fun _ _ _ _ => rfl, ?_, fun x _ => kill x, fun _ => kill c⟩⟩⟩
    intro x _ j _
    dsimp only [row]
    split
    · exact safeOne E
    · intro z _
      rw [mulC, mulZ]
      exact e.zero
  | cons f fs ih =>
    obtain ⟨G, ng, eg, ⟨t⟩⟩ := ih
    obtain ⟨F, nf, gf, h⟩ := frameStep ng hc t f
    exact ⟨F, nf, eg.trans gf, h⟩

theorem makeAll {E : K → Prop} (e : Noise E) (l : List X) (nd : l.Nodup)
    (c : X) (hc : c ∉ l) (al : List A) (all : ∀ i, i ∈ al)
    (fs : A → List (X → K)) :
    ∃ F, Noise F ∧ Extends E F ∧ Nonempty (∀ i, Frame F l c (fs i)) := by
  suffices goal : ∀ xs : List A,
      ∃ F, Noise F ∧ Extends E F ∧ ∀ i ∈ xs, Nonempty (Frame F l c (fs i)) by
    obtain ⟨F, nf, ef, frames⟩ := goal al
    exact ⟨F, nf, ef, ⟨fun i => Classical.choice (frames i (all i))⟩⟩
  intro xs
  induction xs with
  | nil => exact ⟨E, e, .refl _, fun i hi => False.elim (List.not_mem_nil i hi)⟩
  | cons a xs ih =>
    obtain ⟨G, ng, eg, old⟩ := ih
    obtain ⟨F, nf, gf, fresh⟩ := makeFrame ng l nd c hc (fs a)
    refine ⟨F, nf, eg.trans gf, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with eq | mem
    · subst i
      exact fresh
    · exact ⟨(Classical.choice (old i mem)).lift gf⟩

end Star
