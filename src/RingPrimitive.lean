import BuildCell

/-! A rational row is a scalar multiple of an integer row. Its scalar
can be recovered by one integral linear combination of the entries. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {K X : Type} [Mul K]

def RationalScalars (z : Int → K) : Prop :=
  ∀ x : K, ∃ a b : Int, b ≠ 0 ∧ z b * x = z a

/-- Euclidean descent in a subgroup of the integers, including the zero group. -/
theorem rowGenerator (S : Int → Prop) (zero : S 0)
    (step : ∀ {a b}, S a → S b → ∀ k, S (a-b*k)) :
    ∃ g, S g ∧ ∀ a, S a → a = a / g * g := by
  apply Classical.byContradiction
  intro no
  have smaller (g) (sg : S g) : ∃ a, S a ∧ a % g ≠ 0 := by
    apply Classical.byContradiction
    intro stop
    exact no ⟨g,sg,fun a sa => (Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero
      (Classical.byContradiction fun ne => stop ⟨a,sa,ne⟩))).symm⟩
  have descend (n : Nat) : S n → 0 < n → False := by
    induction n using Nat.strongInductionOn with
    | ind n ih =>
      intro sn pos
      obtain ⟨a,sa,ne⟩ := smaller _ sn
      have lo := Int.emod_nonneg a (show (n:Int) ≠ 0 by omega)
      have hi := Int.emod_lt_of_pos a (show 0 < (n:Int) by omega)
      have := Int.toNat_of_nonneg lo
      apply ih (a % (n:Int)).toNat (by omega) _ (by omega)
      rw [Int.toNat_of_nonneg lo,Int.emod_def]
      exact step sa sn _
  obtain ⟨a,sa,ne⟩ := smaller 0 zero
  rw [Int.emod_zero] at ne
  apply descend a.natAbs _ (Int.natAbs_pos.mpr ne)
  rcases Int.natAbs_eq a with e|e
  · rwa [← e]
  rw [e] at sa
  simpa only [Int.mul_one,Int.zero_sub,Int.neg_neg] using step zero sa 1

variable [Add K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K] {z : Int → K}

private theorem rowDenom (hz : IntegerMap z) (rat : RationalScalars z)
    (l : List X) (f : X → K) :
    ∃ b : Int, b ≠ 0 ∧ ∀ x ∈ l, ∃ a, z b * f x = z a := by
  induction l with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons t l ih =>
    obtain ⟨d,nd,done⟩ := ih
    obtain ⟨a,b,nb,h⟩ := rat (f t)
    refine ⟨d*b, Int.mul_ne_zero nd nb,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact ⟨d*a,by rw [hz.mul,mulA,h,hz.mul]⟩
    obtain ⟨p,eq⟩ := done x m
    exact ⟨b*p,by rw [Int.mul_comm d,hz.mul,mulA,eq,hz.mul]⟩

private theorem rowSub (hz : IntegerMap z) (l : List X) (f : X → K) (p q : X → Int) (k : Int) :
    total (fun t => z (p t - q t*k) * f t) l =
      total (fun t => z (p t) * f t) l - z k * total (fun t => z (q t) * f t) l := by
  induction l with
  | nil => rw [total,total,total,mulZ,subS]
  | cons x l ih =>
    rw [total,total,total,ih,dist,cross,hz.sub,Int.mul_comm _ k,hz.mul,
      mulC _ (f x),distS,mulC (f x),mulC (f x),mulA]

theorem primitiveRow (hz : IntegerMap z) (rat : RationalScalars z)
    (l : List X) (nd : l.Nodup) (all : ∀ x, x ∈ l) (f : X → K) :
    ∃ p q : X → Int, ∀ x, f x = z (p x) * total (fun t => z (q t) * f t) l := by
  obtain ⟨b,nb,den⟩ := rowDenom hz rat l f
  obtain ⟨a,eq⟩ := Classical.axiomOfChoice (fun x => den x (all x))
  let S := fun n => ∃ q : X → Int, z b * total (fun t => z (q t) * f t) l = z n
  have zero : S 0 := by
    refine ⟨fun _ => 0,?_⟩
    simp only [hz.zero,mulC (0:K),mulZ,total_zero]
  have step : ∀ {u v}, S u → S v → ∀ k, S (u-v*k) := by
    rintro u v ⟨p,hp⟩ ⟨q,hq⟩ k
    refine ⟨fun t => p t - q t*k,?_⟩
    rw [rowSub hz,distS,hp,swap (z b),hq,hz.sub,Int.mul_comm _ k,hz.mul]
  obtain ⟨g,⟨q,hq⟩,gen⟩ := rowGenerator S zero step
  refine ⟨fun x => a x / g,q,?_⟩
  intro x
  have sx : S (a x) := by
    let p := fun t => if t = x then (1:Int) else 0
    refine ⟨p,?_⟩
    rw [uniqueSum l nd x (all x) _ (fun t ne => by simp only [p,if_neg ne,hz.zero,mulC (0:K),mulZ])]
    simp only [p,if_true,hz.one,mulC (1:K),mulO,eq]
  apply cancelL (r:=z b) (fun h => nb (hz.inj _ _ (h.trans hz.zero.symm)))
  rw [eq,swap (z b),hq,← hz.mul,← gen _ sx]

end Layer
