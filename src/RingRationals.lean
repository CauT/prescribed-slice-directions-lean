import RingPrimitive

/-! A concrete prime field, built from integer pairs with nonzero denominator. -/
namespace Layer
open Diagonal

private structure FracPair where
  num : Int
  den : Int
  nz : den ≠ 0

private def fracRel (x y : FracPair) := x.num * y.den = y.num * x.den

private instance fracSet : Setoid FracPair where
  r := fracRel
  iseqv := by
    refine ⟨fun _ => rfl,fun h => Eq.symm h,?_⟩
    intro x y z xy yz
    apply Int.eq_of_mul_eq_mul_right y.nz
    rw [Int.mul_right_comm,xy,Int.mul_right_comm, yz,Int.mul_right_comm]

/-- Rational scalars with equality by cross multiplication. -/
def FractionField := Quotient fracSet

private def frac (x : FracPair) : FractionField := Quotient.mk _ x

private theorem frac_eq (x y : FracPair) : frac x = frac y ↔ x.num*y.den = y.num*x.den :=
  ⟨fun h => Quotient.exact (s:=fracSet) h,fun h => Quotient.sound (s:=fracSet) (a:=x) (b:=y) h⟩

private theorem byFrac {P : FractionField → Prop} (x : FractionField)
    (h : ∀ a, P (frac a)) : P x := Quotient.inductionOn x h

def fracInt (n : Int) : FractionField := frac ⟨n,1,by decide⟩
instance : OfNat FractionField 0 := ⟨fracInt 0⟩
instance : OfNat FractionField 1 := ⟨fracInt 1⟩

private def liftPair (op : FracPair → FracPair → FracPair)
    (preserves : ∀ x y z t, fracRel x z → fracRel y t → fracRel (op x y) (op z t)) :
    FractionField → FractionField → FractionField :=
  Quotient.lift₂ (fun x y => frac (op x y))
    (fun x y z t h k => Quotient.sound (preserves x y z t h k))

private def pairSum (f : Int → Int → Int) (x y : FracPair) : FracPair :=
  ⟨f (x.num*y.den) (y.num*x.den),x.den*y.den,Int.mul_ne_zero x.nz y.nz⟩

private def sumLift (f : Int → Int → Int)
    (dist : ∀ a b c, f a b * c = f (a*c) (b*c)) : FractionField → FractionField → FractionField :=
  liftPair (pairSum f) (by
    intro x y z t hx hy
    simp only [fracRel,pairSum,dist] at *
    congr 1
    · calc
        _ = x.num*z.den * (y.den*t.den) := by ac_rfl
        _ = _ := by rw [hx]; ac_rfl
    · calc
        _ = y.num*t.den * (x.den*z.den) := by ac_rfl
        _ = _ := by rw [hy]; ac_rfl)

instance : Add FractionField := ⟨sumLift (· + ·) Int.add_mul⟩
instance : Sub FractionField := ⟨sumLift (· - ·) Int.sub_mul⟩

private def pairProd (x y : FracPair) : FracPair :=
  ⟨x.num*y.num,x.den*y.den,Int.mul_ne_zero x.nz y.nz⟩

instance : Mul FractionField := ⟨liftPair pairProd (by
  intro x y z t hx hy
  simp only [fracRel,pairProd] at *
  calc
    _ = x.num*z.den * (y.num*t.den) := by ac_rfl
    _ = _ := by rw [hx,hy]; ac_rfl)⟩

private theorem frac_add (x y : FracPair) : frac x + frac y = frac (pairSum (· + ·) x y) := rfl
private theorem frac_sub (x y : FracPair) : frac x - frac y = frac (pairSum (· - ·) x y) := rfl
private theorem frac_mul (x y : FracPair) : frac x * frac y = frac (pairProd x y) := rfl
private theorem frac_zero : (0 : FractionField) = fracInt 0 := rfl
private theorem frac_one : (1 : FractionField) = fracInt 1 := rfl

theorem fracInt_spec : IntegerMap fracInt := by
  constructor
  · rfl
  · rfl
  all_goals intros; simp_all only [fracInt,frac_add,frac_sub,frac_mul,frac_eq,pairSum,pairProd,Int.mul_one]

theorem fracInt_rat : RationalScalars fracInt := by
  intro x
  induction x using byFrac with
  | h a =>
    refine ⟨a.num,a.den,a.nz,?_⟩
    simp only [fracInt,frac_mul,frac_eq,pairProd,Int.mul_one,Int.one_mul,Int.mul_comm]

instance : Laws FractionField := by
  constructor
  case ne => exact fun eq => (by decide : (1:Int) ≠ 0) (fracInt_spec.inj 1 0 eq)
  case divide =>
    intro a b
    induction a using byFrac with
    | h x =>
      induction b using byFrac with
      | h y =>
        intro ne
        have nx : x.num ≠ 0 := by simpa only [frac_zero,fracInt,Ne,frac_eq,Int.mul_one,Int.zero_mul] using ne
        refine ⟨frac ⟨y.num*x.den,y.den*x.num,Int.mul_ne_zero y.nz nx⟩,?_⟩
        rw [frac_mul,frac_eq]
        simp only [pairProd]
        ac_rfl
  all_goals
    repeat (intro x; induction x using byFrac)
    simp only [frac_zero,frac_one,fracInt,frac_add,frac_sub,frac_mul,frac_eq,pairSum,pairProd,
      Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_zero,Int.zero_mul,
      Int.mul_one,Int.one_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;> omega

end Layer
