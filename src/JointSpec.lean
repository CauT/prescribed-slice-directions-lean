import AlphabetTheorems
import FixedSections

/-! Local coordinates of the two projections. All entries here refer to one tensor. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {K : Type} [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]

abbrev JTensor (K : Type) := Tensor (Fin 3) (Fin 4) K

def jcell (Z : JTensor K) (x u i j l : Fin 4) (A B : K) : K :=
  Z (word3 i j l) + A * Z (word3 x j l) + B * Z (word3 i u l) + A * (B * Z (word3 x u l))

structure JointBox (s : Scale K) (h : Nat) (c : Fin 4) (Z : JTensor K) where
  x : Fin 4
  y : Fin 4
  u : Fin 4
  xy : x ≠ y
  xu : x ≠ u
  yu : y ≠ u
  xc : x ≠ c
  yc : y ≠ c
  uc : u ≠ c
  p : K
  sp : Level s 0 p
  q : K
  sq : Level s 0 q
  a : K
  sa : Level s 0 a
  b : K
  sb : Level s 0 b
  f : K
  sf : Level s 0 f
  g : K
  sg : Level s 0 g
  α : K
  sα : Level s 0 α
  β : K
  sβ : Level s 0 β
  η : K
  sη : Level s 0 η
  θ : K
  sθ : Level s 0 θ
  heavyL : ∀ P, Level s 0 P → p = s.pow h * P → ¬ s.E P
  heavyR : ∀ Q, Level s 0 Q → q = s.pow h * Q → ¬ s.E Q
  H : Fin 4 → K
  eqYY : ∀ l, jcell Z x u y y l (s.pow h * a) (s.pow h * b) = H l
  eqCY : ∀ l, jcell Z x u c y l p (s.pow h * b) = α * H l
  eqYC : ∀ l, jcell Z x u y c l (s.pow h * a) q = β * H l
  eqCC : ∀ l, jcell Z x u c c l p q = (α * β) * H l
  eqCX : ∀ l, jcell Z x u c x l p (s.pow h * g) = (α * (s.pow h * θ)) * H l
  eqUC : ∀ l, jcell Z x u u c l (s.pow h * f) q = ((s.pow h * η) * β) * H l
  eqYX : ∀ l, jcell Z x u y x l (s.pow h * a) (s.pow h * g) = (s.pow h * θ) * H l
  eqUY : ∀ l, jcell Z x u u y l (s.pow h * f) (s.pow h * b) = (s.pow h * η) * H l

end Layer
