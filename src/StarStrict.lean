import StarArithmetic
import StarBoundary

/-! Pivot exchange supplies the lower bound on the ordinary block and
the equality structure. The same one-star and all-star tests apply
with either threshold, including b = 0 and h = 1. -/
namespace Star
open Diagonal Diagonal.Laws Bands
open scoped Classical
variable {A X K : Type}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {E E₀ : K → Prop} {bs : List (Piece A X K)} {T : Tensor A X K}
variable {l : List X} {al : List A} {q r : K} {c : X}
variable {fr : ∀ i, Frame E₀ l c (factors bs i)}

theorem covering (s : Sheet bs T l c al) (h : Profile E q 1 c T) :
    ∃ F, Noise F ∧ Extends E F ∧ ∃ g : ∀ i, Frame F l c (factors bs i),
      ∀ t ∈ l, ∃ i, t ∉ (g i).free := by
  obtain ⟨hc,nl⟩ := List.nodup_cons.mp s.xn
  obtain ⟨F,f,ef,⟨g⟩⟩ := makeAll h.e l nl c hc al s.all (factors bs)
  obtain ⟨G,ng,fg,answer⟩ := pivotCover s (h.extend f ef) g l
  exact ⟨G,ng,ef.trans fg,answer⟩

theorem noTight (s : Sheet bs T l c al) (h : Control E q r c T) (core : Core E q r fr) : False := by
  let P := fun (F : K → Prop) (i : A) => ∀ t, t ∈ l → Tiny F q ((fr i).row c t)
  obtain ⟨F,f,ef,rows⟩ := collect h.e P
    (fun _ _ fg _ a t ht => (a t ht).extend fg)
    (fun _ nf ext => boundaryAxis s (h.extend nf ext) (core.larger ext)) al
  let w := fun i => (fr i).row c
  have unit (i : A) : w i c = 1 := by
    dsimp only [w]
    rw [(fr i).coeff c (by simp) c (by simp),if_pos rfl]
  have small (i : A) (x : X) (ne : x ≠ c) : Tiny F (1*q) (w i x) := by
    rw [mulC,mulO]
    exact rows i (s.all i) x ((List.mem_cons.mp (s.xa x)).resolve_left ne)
  have noise (x : K) (hx : Tiny F (1*q) x) : F x := tinyOne.mp (hx.drop (ef.2 _ h.sq))
  have safe (i x) : Safe F (w i x) := by
    by_cases eq : x = c
    · rw [eq,unit]; exact safeOne _
    · exact fun _ hx => f.mul (noise _ (small i x eq)) hx
  have val := probe s (h.ordinary.extend f ef) (fun _ t => t) w
    (fun i => (fr i).extra (core.count i))
    safe c (fun x ne => ⟨Classical.choice s.first, tinyOne.mpr (noise _ (small _ x ne))⟩) (by
      intro y i j neq _
      by_cases eq : y i = c
      · exact ⟨j,small _ _ (fun e => neq (eq.trans e.symm))⟩
      · exact ⟨i,small _ _ eq⟩)
  rw [prodUnit al _ (fun i _ => unit i)] at val
  exact f.proper (tinyOne.mp val)

variable {z : Int → K} {m : Int} {b h n : Nat} {Z G : Tensor A X K}

/-- The ordinary-block lower bound and the strict improvement share
the exchange argument. The supplied stronger estimate is only needed
when equality on the ordinary block is to be ruled out. -/
theorem pivotBound (hz : IntegerMap z) (hm : 2 ≤ m) (ok : Admissible z m b h c Z G)
    (pos : 0 < h) (axes : Tabulate.FiniteList A) (a d e : A)
    (ad : a ≠ d) (ae : a ≠ e) (de : d ≠ e)
    (nd : (c::l).Nodup) (all : ∀ x, x ∈ c::l) (use : Uses n Z) :
    l.length ≤ n ∧ (∀ u, Control (Multiple z m) (z (m^b)) u c Z → l.length+1 ≤ n) := by
  by_cases small : n ≤ l.length
  case neg => exact ⟨by omega,fun _ _ => by omega⟩
  obtain ⟨al,na,aa⟩ := axes
  obtain ⟨bs,len,rep⟩ := obtainPieces use
  have s : Sheet bs Z l c al := ⟨rep,na,aa,nd,all,twoOthers a d e ad ae de,⟨a⟩⟩
  have h₀ := arithmetic hz hm ok pos
  rw [Int.pow_zero,hz.one] at h₀
  obtain ⟨F,f,ef,g,cover⟩ := covering s h₀
  have size : bs.length ≤ l.length := by omega
  have lower := (exclusive al na aa (List.nodup_cons.mp nd).2 size g cover).1
  refine ⟨by omega,?_⟩
  intro u h
  have strong := h.extend f ef
  exact False.elim (noTight s strong (core s strong size g cover))

theorem restricted (hz : IntegerMap z) (hm : 2 ≤ m) (ok : Admissible z m b h c Z G)
    (pos : 0 < h) (axes : Tabulate.FiniteList A) (a d e : A)
    (ad : a ≠ d) (ae : a ≠ e) (de : d ≠ e)
    (nd : (c::l).Nodup) (all : ∀ x, x ∈ c::l) (use : Uses n Z) : l.length ≤ n :=
  (pivotBound hz hm ok pos axes a d e ad ae de nd all use).1

/-- With one ordinary label k=0 suffices. Otherwise set k=b. -/
theorem strict (hz : IntegerMap z) (hm : 2 ≤ m) (ok : Admissible z m b h c Z G)
    {k : Nat} (gt : b+k < h) (cost : k = b ∨ (∀ x y, x ≠ c → y ≠ c → x = y))
    (axes : Tabulate.FiniteList A) (a d e : A)
    (ad : a ≠ d) (ae : a ≠ e) (de : d ≠ e)
    (nd : (c::l).Nodup) (all : ∀ x, x ∈ c::l) (use : Uses n Z) : l.length + 1 ≤ n := by
  have data := arithmetic hz hm ok gt
  rw [intPowerAdd,hz.mul] at data
  exact (pivotBound hz hm ok (by omega) axes a d e ad ae de nd all use).2 (z (m^k))
    ⟨data,safeInt hz _ _,safeInt hz _ _,cost.imp_left (fun eq => by rw [eq])⟩

end Star
