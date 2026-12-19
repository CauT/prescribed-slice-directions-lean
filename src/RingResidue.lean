import LayerSpec

/-! Reduction and lifting of ordered slices over a finite cyclic ring. The
factors can be lifted separately, even when the modulus is composite. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip

variable {A X K K' : Type}

private def sendPiece (p : K → K') (b : Piece A X K) : Piece A X K' :=
  ⟨b.axis, p ∘ b.first, p ∘ b.rest, fun x y h => congrArg p (b.away x y h)⟩

section
variable [Add K] [Mul K] [OfNat K 0] [Add K'] [Mul K'] [OfNat K' 0]

private theorem sendSum (p : K → K') (zero : p 0 = 0)
    (add : ∀ x y, p (x+y) = p x + p y) (mul : ∀ x y, p (x*y) = p x * p y)
    (bs : List (Piece A X K)) (w : A → X) :
    p (total (fun b => b.value w) bs) = total (fun b => b.value w) (bs.map (sendPiece p)) := by
  induction bs with
  | nil => exact zero
  | cons b bs ih => rw [List.map_cons,total,total,add,ih,Piece.value,mul]; rfl

theorem realize_map {L : List A} {T : Tensor A X K} (p : K → K') (zero : p 0 = 0)
    (add : ∀ x y, p (x+y) = p x + p y) (mul : ∀ x y, p (x*y) = p x * p y)
    (rep : Realizes L T) : Realizes L (fun w => p (T w)) := by
  obtain ⟨bs,rfl,eq⟩ := rep
  refine ⟨bs.map (sendPiece p),List.map_map ..,?_⟩
  intro w
  exact (congrArg p (eq w)).trans (sendSum p zero add mul bs w)

end

/-- Canonical residue modulo q+1, with the standard operations on Fin. -/
def residue (q : Nat) (t : Int) : Fin (q+1) :=
  ⟨(t % ↑(q+1 : Nat)).toNat,
    (Int.toNat_lt (Int.emod_nonneg _ (by omega))).mpr (Int.emod_lt_of_pos _ (by omega))⟩

theorem residue_val (q : Nat) (t : Int) :
    ((residue q t).val : Int) = t % ((q:Int)+1) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem residue_eq (q : Nat) (x y : Int) :
    residue q x = residue q y ↔ ∃ t : Int, x - y = ((q:Int)+1)*t := by
  rw [Fin.ext_iff,← Int.ofNat_inj,residue_val,residue_val,
    Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.dvd_def]
  exact ⟨Int.dvd_of_emod_eq_zero, Int.emod_eq_zero_of_dvd⟩

theorem residue_zero (q : Nat) : residue q 0 = 0 := by
  rw [Fin.ext_iff,← Int.ofNat_inj,residue_val,Int.zero_emod,Fin.val_zero,Int.ofNat_zero]

theorem residue_add (q : Nat) (x y : Int) :
    residue q (x+y) = residue q x + residue q y := by
  rw [Fin.ext_iff,← Int.ofNat_inj,residue_val,Fin.val_add,Int.ofNat_emod,
    Int.natCast_add,residue_val,residue_val,Int.add_emod x y]
  rfl

theorem residue_mul (q : Nat) (x y : Int) :
    residue q (x*y) = residue q x * residue q y := by
  rw [Fin.ext_iff,← Int.ofNat_inj,residue_val,Fin.val_mul,Int.ofNat_emod,
    Int.natCast_mul,residue_val,residue_val,Int.mul_emod x y]
  rfl

theorem residue_rep (q : Nat) (t : Fin (q+1)) : residue q t.val = t := by
  rw [Fin.ext_iff,← Int.ofNat_inj,residue_val]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem residue_iff (q : Nat) (L : List A) (H : Tensor A X Int) :
    Realizes L (fun w => residue q (H w)) ↔
    ∃ U : Tensor A X Int, Realizes L U ∧ ∀ w, ∃ t : Int, H w - U w = ((q:Int)+1)*t := by
  constructor
  · rintro ⟨bs,rfl,eq⟩
    let lift (x : Fin (q+1)) : Int := x.val
    let cs := bs.map (sendPiece lift)
    have split : cs.map (sendPiece (residue q)) = bs := by
      have round : (sendPiece (residue q) ∘ sendPiece lift : Piece A X _ → Piece A X _) = id := by
        funext b
        simp only [sendPiece,Function.comp_def,lift,residue_rep,id]
      rw [List.map_map,round,List.map_id]
    refine ⟨fun w => total (fun b => b.value w) cs,⟨cs,List.map_map ..,fun _ => rfl⟩,?_⟩
    intro w
    apply (residue_eq q _ _).mp
    apply (eq w).trans
    rw [sendSum (residue q) (residue_zero q) (residue_add q) (residue_mul q),split]
  rintro ⟨U,rep,cong⟩
  have eq : (fun w => residue q (H w)) = (fun w => residue q (U w)) :=
    funext fun w => (residue_eq q _ _).mpr (cong w)
  rw [eq]
  exact realize_map _ (residue_zero q) (residue_add q) (residue_mul q) rep

end Layer
