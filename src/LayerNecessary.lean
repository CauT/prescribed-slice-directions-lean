import LayerPair
import GraphRound
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat}
variable {s : Scale K} {b : Budget A} {H : Int} {c : X} {T : Tensor A X K}
variable {l : List X} {al : List A} {bs : List (Piece A X K)}
variable (B : Bench s b H c T bs l al)
variable {S : List A} {y : A → X}

theorem Bench.single {i : A} (ax : ∀ j ∈ bs.map Piece.axis, j = i)
    (x : X) (px : B.piv i x) : Level s H (B.S i x) :=
  B.rowBound i x px.1 (Int.le_refl _) (fun j _ ji p => False.elim (ji (ax j (B.used p))))

theorem Bench.canOmit (gt : B.Strict) (p : Pick B S y) : ∃ i, i ∉ S := by
  apply Classical.byContradiction
  intro all
  have full (i) : i ∈ S := Classical.byContradiction fun h => all ⟨i,h⟩
  have ord (i) : y i ≠ c := (p.ord i).mp (full i)
  obtain ⟨i⟩ := B.sh.first
  obtain ⟨j,ji,_⟩ := B.sh.axes i i
  have diff : y j ≠ y i := fun eq =>
    ji (B.unique (p.piv j (full j)) (eq.symm ▸ p.piv i (full i)))
  have off := B.off y j i diff (fun ok => by obtain ⟨k,hk⟩ := ok.1; exact ord k hk)
  exact p.small ((off.times (levelProd _ _ (fun k _ => B.safe gt k _))).down
    (by have := B.pos; omega))

theorem Bench.pattern {B : Bench s b h c T bs l al} (len : bs.length = l.length) :
    Pattern b h (bs.map Piece.axis) := by
  obtain ⟨U,v,p⟩ := B.pick
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ p.non
  have sub (j) (mem : j ∈ U) := B.used (p.piv j mem)
  by_cases ax : ∀ j ∈ bs.map Piece.axis, j = i
  · refine .inl ⟨i,sub i hi,ax,?_⟩
    have eq : U = [i] := by
      cases U with
      | nil => simp at hi
      | cons u us =>
        have ui := ax u (sub u (by simp))
        subst u
        have nd := (List.nodup_cons.mp p.nd).1
        cases us with
        | nil => rfl
        | cons j l =>
          have ji := ax j (sub j (by simp))
          exact False.elim (nd (by simp [ji]))
    subst U
    have cost := p.cost
    have prodEq : prod (fun k => B.S k (v k)) [i] = B.S i (v i) := by simp [prod,mulO]
    have memEq : (fun k => k ∈ [i]) = (fun k => k = i) := by funext; simp
    rw [prodEq,memEq] at cost
    exact Nat.le_of_not_lt fun bad => cost ((B.single ax _ (p.piv i hi)).down (by omega))
  obtain ⟨j,nj⟩ := Classical.not_forall.mp ax
  have hj : j ∈ bs.map Piece.axis := Classical.byContradiction fun miss =>
    nj (fun t => False.elim (miss t))
  have ij : i ≠ j := fun e => nj (fun _ => e.symm)
  refine .inr ⟨⟨i,sub i hi,j,hj,ij⟩,?_⟩
  have size : 2 ≤ (bs.map Piece.axis).length := by
    have a := Strip.count (ys:=bs.map Piece.axis) (xs:=[i,j]) (by simp [ij])
      (by intro k hk; simp at hk; rcases hk with rfl|rfl; exact sub _ hi; exact hj)
    exact a
  by_cases gt : B.Strict
  case neg =>
    obtain ⟨k,nk⟩ := Classical.not_forall.mp gt
    obtain ⟨x,nx⟩ := Classical.not_forall.mp nk
    have pk : B.piv k x := Classical.byContradiction fun f => nx (fun u => False.elim (f u))
    have le : h ≤ one b k := by omega
    obtain ⟨a,ak,_⟩ := B.sh.axes k k
    refine ⟨[k],by simp,by simp,⟨a,by simp [ak]⟩,?_,.inl ⟨by simpa using size,?_⟩⟩
    · simpa using B.used pk
    · simp [delta,total,Nat.sub_eq_zero_of_le le]
  refine ⟨U,p.nd,p.non,B.canOmit gt p,sub,?_⟩
  have low (k) (hk : k ∈ U) : Level s (delta b h k) (B.S k (v k)) := by
    have less := gt _ _ (p.piv k hk)
    exact (B.raw _ _ ((p.ord k).mp hk)).down (by unfold delta; omega)
  by_cases few : U.length < l.length
  · refine .inl ⟨by rw [List.length_map,len]; exact few,?_⟩
    have key := levelTotal (s:=s) (f:=fun k => B.S k (v k)) low
    exact Nat.le_of_not_lt fun bad => p.cost (key.down (by omega))
  have eq := Nat.le_antisymm p.bound (Nat.le_of_not_lt few)
  rw [List.length_map] at size
  exact .inr ⟨by rw [List.length_map,len,eq],roundPairs p.nd low
    (B.adj gt p eq.symm (by omega)) p.cost⟩

theorem patternOf {Z G : Tensor (Fin d) (Fin n) K} {c : Fin n}
    {b : Budget (Fin d)} {slots : List (Fin d)}
    (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h) (hd : 3 ≤ d)
    (ok : Valid z m b h c Z G) (rep : Realizes slots Z) (len : slots.length ≤ n-1) :
    slots.length = n-1 ∧ Pattern b h slots := by
  obtain ⟨ps,rfl,rep⟩ := rep
  rw [List.length_map] at len ⊢
  obtain ⟨eq,_,_,_,_,ls,⟨B⟩⟩ := setup hz hm hh hd ok rep len
  exact ⟨eq,B.pattern (by omega)⟩

end Layer
