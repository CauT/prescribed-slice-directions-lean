import AlphabetChart
import AlphabetSupport
import AlphabetCount

/-! A prescribed minimal decomposition forces an actual entry of M to
require at least (n-1)h powers of m. This also rules out repeated axes. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n h : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int}
variable {W : (Fin d → Fin n) → Prop} {b : (Fin d → Fin n) → Nat}
variable {slots : List (Fin d)} {Z G : Tensor (Fin d) (Fin n) K}

/-- The coefficient need not attain the allowed budget. Every exponent
clearing this coefficient still meets the threshold. -/
theorem alphabetForced (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : 3 ≤ n) (len : slots.length = n-1)
    (ok : AlphabetSupport z m W b h Z G) (real : Realizes slots Z) :
    slots.Nodup ∧ ∃ y t, W y ∧ (∀ x, ∃ i, y i = x) ∧
      (∀ i, i ∈ slots ↔ y i ≠ t) ∧ Z y + G y ≠ 0 ∧
      ∀ e, Grid z m e (Z y + G y) → (n-1)*h ≤ e := by
  obtain ⟨ps,rfl,rep⟩ := real
  let c : Fin n := ⟨0,by omega⟩
  obtain ⟨q,sup⟩ := alphabetSupported hz hn ok c
  obtain ⟨_,s,rfl,rfl,l,_,⟨B⟩⟩ := setup hz hm hh hd ((support_iff hz hd).mpr sup)
    rep (by rw [List.length_map] at len; omega)
  obtain ⟨t,y,S,⟨i,j,ne⟩,ns,ord,sub,low,cost⟩ := B.alphabetHit (alphabetOff ok)
  obtain ⟨good,all,nz,grid⟩ := alphabetEntry ok y i j ne low
  obtain ⟨nd,perm⟩ := alphabetSlots len ns sub ord all
  obtain ⟨size,mem,_⟩ := axisPermFacts perm
  refine ⟨nd,y,t,good,all,fun k => (mem k).symm.trans (ord k),nz,?_⟩
  intro e cap
  apply Nat.le_of_not_lt
  intro fail
  apply cost
  apply (grid e cap).down
  rw [size,len,← Int.ofNat_mul]
  omega

theorem alphabetNecessary (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hd : 3 ≤ d) (hn : 3 ≤ n) (len : slots.length = n-1)
    (ok : AlphabetSupport z m W b h Z G) (real : Realizes slots Z) :
    AlphabetFit W b h slots := by
  obtain ⟨nd,y,t,good,all,ord,nz,low⟩ := alphabetForced hz hm hh hd hn len ok real
  obtain ⟨i,j,_,ij,_,_⟩ := threeAxes hn
  obtain ⟨u,hu⟩ := all i
  obtain ⟨v,hv⟩ := all j
  have ne : y u ≠ y v := by rwa [hu,hv]
  exact ⟨nd,y,good,all,⟨t,ord⟩,by rw [len]; exact low _ (ok.2.2 y u v ne nz).2.2⟩

end Layer
