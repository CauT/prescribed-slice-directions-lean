import JointLevel

/-! Entry estimates in order three. A forbidden off-diagonal coordinate of Z
is exactly minus a multiple of the modulus in the integer image. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {s : Scale K} {h : Nat} {c : Fin 4} {Z G : JTensor K} {a : Fin 3 → Nat}

variable (ok : AxisSupport s.z s.m a h c Z G)
include ok

theorem jgrid (cap : ∀ i, a i ≤ h) (w : Fin 3 → Fin 4) :
    ∃ t, s.pow h * Z w = s.z t := by
  obtain ⟨t,ht⟩ := (axisValid s.hz (by decide) ok).1 w
  have le : axisBudget a (fun i => w i ≠ c) ≤ h := by
    unfold axisBudget
    split
    · exact cap _
    · omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le le
  refine ⟨s.m^j*t,?_⟩
  rw [Scale.pow, hj,Nat.add_comm,intPowerAdd,s.hz.mul,mulA,ht,s.hz.mul]

theorem jcovered (cap : ∀ i, a i ≤ h) (w : Fin 3 → Fin 4) :
    Level s 0 (s.pow h * Z w) := by
  obtain ⟨t,ht⟩ := jgrid ok cap w
  rw [ht]; exact s.safe (s.int t)

theorem jprice (w : Fin 3 → Fin 4) (i : Fin 3) (wi : w i = c)
    (rest : ∀ j, j ≠ i → w j ≠ c) (unit : ¬ s.E (s.pow h * Z w)) (le : a i ≤ h) :
    a i = h := by
  obtain ⟨t,ht⟩ := (axisValid s.hz (by decide) ok).1 w
  rw [axisFace a wi rest] at ht
  apply Classical.byContradiction
  intro ne
  exact unit (lvl_noise ((jpow s h).mul (s.denom (a i) ⟨t,ht⟩)) (by omega))

theorem jdiag (x : Fin 4) : JMod s h (Z (word3 x x x)) 1 := by
  have eq : word3 x x x = fun _ => x := by funext j; simp [word3]
  rw [eq,← ok.2.1 x]
  exact ((JMod.same _).plus (s.multiply h (ok.1 _))).symm

omit [Laws K] in
theorem joff {i j k : Fin 4} (diff : i ≠ j ∨ i ≠ k)
    (bad : (i ≠ c ∧ j ≠ c ∧ k ≠ c) ∨ i = j ∨ i = k ∨ j = k) :
    ∃ t : Int, Z (word3 i j k) + s.pow h * s.z t = 0 := by
  let w := word3 i j k
  obtain ⟨t,ht⟩ := ok.1 w
  refine ⟨t,?_⟩
  change Z w + s.z _ * _ = _
  rw [← s.hz.mul,← ht]
  apply Classical.byContradiction
  intro nz
  obtain ⟨v,hv⟩ : ∃ v : Fin 3, w 0 ≠ w v := by
    rcases diff with d|d
    · exact ⟨1,d⟩
    · exact ⟨2,d⟩
  obtain ⟨b,star,others,⟨l,r,lb,rb,ne⟩,_⟩ :=
    (axisSupport_words (by decide) |>.mp ok).2.2 w 0 v hv nz
  have alt (e : Fin 3) : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  have lr : l ≠ r := fun e => ne (congrArg w e)
  have lb' := others l lb
  have rb' := others r rb
  rcases alt b with rfl|rfl|rfl <;> rcases alt l with rfl|rfl|rfl <;>
    rcases alt r with rfl|rfl|rfl <;> first | omega | skip
  all_goals
    simp only [w,word3] at star lb' rb' ne
    simp at star lb' rb' ne
    rcases bad with ⟨bi,bj,bk⟩|b|b|b <;> omega

theorem jbad {i j k : Fin 4} (diff : i ≠ j ∨ i ≠ k)
    (bad : (i ≠ c ∧ j ≠ c ∧ k ≠ c) ∨ i = j ∨ i = k ∨ j = k) :
    Level s h (Z (word3 i j k)) := by
  obtain ⟨t,ht⟩ := joff ok diff bad
  have d := (s.zero (h:Int)).sub ((jpow s h).times (s.safe (s.int t)))
  rwa [← ht,addSub] at d

end Layer
