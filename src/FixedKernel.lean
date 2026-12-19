import LayerSpec

/-! A homogeneous system with one more variable than equations.
The spare row may be the distinguished coordinate itself. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star
open scoped Classical
variable {K X : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]

theorem nonzeroPerp (c : X) (xs : List X) (nd : (c::xs).Nodup)
    (fs : List (X → K)) (len : fs.length = xs.length) :
    ∃ v, Perp (c::xs) fs v ∧ ∃ j ∈ c::xs, v j ≠ 0 := by
  obtain ⟨nc,ns⟩ := List.nodup_cons.mp nd
  obtain ⟨_,_,_,⟨t⟩⟩ := makeFrame (zeroNoise K) xs ns c nc fs
  suffices good : ∃ j ∈ c::t.free, Perp (c::xs) fs (t.row j) by
    obtain ⟨j,hj,kill⟩ := good
    refine ⟨_,kill,j,List.mem_cons.mpr ((List.mem_cons.mp hj).imp_right (t.sub j)),?_⟩
    rw [t.coeff _ hj _ hj, if_pos rfl]
    exact ne
  by_cases empty : t.free = []
  · exact ⟨c,by simp,t.extra (by rw [empty,len]; simp)⟩
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ empty
  exact ⟨a,List.mem_cons_of_mem _ ha,t.kill a ha⟩

variable {A : Type} [DecidableEq A] {a b : A}

/-- Vary just the first two indicated coordinates of a word. -/
def sectionWord (a b : A) (w : A → X) (i j : X) (s : A) : X :=
  if s = a then i else if s = b then j else w s

def dotOn (xs : List X) (v f : X → K) := total (fun j => v j * f j) xs

private theorem dotAdd (xs : List X) (v f g : X → K) :
    dotOn xs v (fun j => f j + g j) = dotOn xs v f + dotOn xs v g := by
  simp only [dotOn,dist,total_add]

private theorem dotScale (xs : List X) (v f : X → K) (c : K) :
    dotOn xs v (fun j => c * f j) = c * dotOn xs v f := by
  induction xs with
  | nil => simp only [dotOn,total,mulZ]
  | cons j xs ih =>
    unfold dotOn at ih ⊢
    rw [total,total,ih,dist,swap _ c]

/-- All matrix sections have the same image line after the second-axis
factors are annihilated. We keep the functional R so that imposing one
more homogeneous equation can force a chosen section to vanish. -/
theorem commonLine {Z : Tensor A X K} (ba : b ≠ a) (h : Realizes [a,b,b] Z) :
    ∃ (f g t : X → K) (R : (A → X) → X → K),
      ∀ xs v, dotOn xs v g = 0 → dotOn xs v t = 0 →
      ∀ i w, dotOn xs v (fun j => Z (sectionWord a b w i j)) = f i * dotOn xs v (R w) := by
  obtain ⟨ps,axes,rep⟩ := h
  match ps with
  | [⟨a',f,r,hr⟩,⟨b',g,s,hs⟩,⟨c,t,u,hu⟩] =>
    simp at axes
    obtain ⟨e₁,e₂,e₃⟩ := axes
    subst a' b' c
    refine ⟨f,g,t,fun w j => r (sectionWord a b w (w a) j),?_⟩
    intro xs v vg vt i w
    have eq : (fun j => Z (sectionWord a b w i j)) = fun j =>
        f i * r (sectionWord a b w (w a) j) +
        (s (sectionWord a b w i (w b)) * g j +
         u (sectionWord a b w i (w b)) * t j) := by
      funext j
      rw [rep]
      simp only [total,Piece.value,addZ]
      rw [hr (sectionWord a b w i j) (sectionWord a b w (w a) j)
            (by intro e ne; simp [sectionWord,ne]),
          hs (sectionWord a b w i j) (sectionWord a b w i (w b))
            (by intro e ne; simp [sectionWord,ne]),
          hu (sectionWord a b w i j) (sectionWord a b w i (w b))
            (by intro e ne; simp [sectionWord,ne])]
      simp only [sectionWord,ba,if_false,if_true,mulC (g j),mulC (t j)]
    rw [eq,dotAdd,dotAdd,dotScale,dotScale,dotScale,vg,vt,mulZ,mulZ,addZ,addZ]
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at axes

end Layer
