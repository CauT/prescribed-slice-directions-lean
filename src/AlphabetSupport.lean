import AlphabetSpec
import ProfileCore
import BuildCell

/-! Use any label to obtain a pivot partition. The uniform denominator
here is temporary. The last contraction will use the actual word budget. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n h : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int}
variable {W : (Fin d → Fin n) → Prop} {b : (Fin d → Fin n) → Nat}
variable {slots : List (Fin d)} {Z G : Tensor (Fin d) (Fin n) K}

theorem alphabetSupported (hz : IntegerMap z) (hn : 3 ≤ n)
    (ok : AlphabetSupport z m W b h Z G) (c : Fin n) :
    ∃ q : Nat, Supported z m (fun _ => q) h c Z G := by
  obtain ⟨words,_,all⟩ := Tabulate.arrow (Tabulate.fin d) (Tabulate.fin n)
  refine ⟨total b words, ok.1,ok.2.1,?_⟩
  intro y i j diff nz
  obtain ⟨_,surj,a,ha⟩ := ok.2.2 y i j diff nz
  refine ⟨⟨surj c,?_⟩,?_⟩
  · intro u hu t _ same
    obtain ⟨x,v,w,xv,xw,vw⟩ := threeAxes hn
    obtain ⟨r,rc,rt⟩ := twoOthers x v w xv xw vw c t
    obtain ⟨k,rfl⟩ := surj r
    exact rt (same k (fun e => rc (e ▸ hu)))
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (leTotal b (all y))
  refine ⟨m^k*a,?_⟩
  rw [hk,Nat.add_comm,intPowerAdd,hz.mul,mulA,ha,hz.mul]

theorem alphabetLower (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : 3 ≤ n) (ok : AlphabetSupport z m W b h Z G) :
    ∀ k, Uses k Z → n-1 ≤ k := by
  obtain ⟨_,sup⟩ := alphabetSupported hz hn ok ⟨0,by omega⟩
  exact profileLower hz hm hh hd sup

variable {s : Scale K} (ok : AlphabetSupport s.z s.m W b h Z G)

include ok in
theorem alphabetOff (v : Fin d → Fin n) (i j) (ne : v i ≠ v j)
    (no : ¬ (∀ x, ∃ k, v k = x)) : Level s h (Z v) := by
  have eq : Z v + G v = 0 :=
    Classical.byContradiction fun nz => no (ok.2.2 v i j ne nz).2.1
  have high := (s.zero h).sub (s.multiply h (ok.1 v))
  rwa [← eq,addSub] at high

include ok in
theorem alphabetEntry (y : Fin d → Fin n) (i j) (ne : y i ≠ y j)
    (low : ¬ Level s h (Z y)) :
    W y ∧ (∀ t, ∃ k, y k = t) ∧ Z y + G y ≠ 0 ∧
      ∀ e : Nat, Grid s.z s.m e (Z y + G y) → Level s (-(e:Int)) (Z y) := by
  have high := s.multiply h (ok.1 y)
  have live : Z y + G y ≠ 0 := by
    intro e
    have p := (s.zero h).sub high
    rw [← e,addSub] at p
    exact low p
  obtain ⟨good,all,_⟩ := ok.2.2 y i j ne live
  refine ⟨good,all,live,?_⟩
  intro e cap
  have grid := s.denom e (x:=Z y + G y) cap
  simpa only [addSub] using grid.sub (high.down (by omega))

end Layer
