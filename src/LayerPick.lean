import LayerRaw
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat}
variable {s : Scale K} {b : Budget A} {H : Int} {c : X} {T : Tensor A X K}
variable {l : List X} {al : List A} {bs : List (Piece A X K)}
variable (B : Bench s b H c T bs l al)

theorem setup {Z G : Tensor (Fin d) (Fin n) K} {c : Fin n}
    {b : Budget (Fin d)} {ps : List (Piece (Fin d) (Fin n) K)}
    (hz : IntegerMap z) (hm : 2 ≤ m) (hh : 1 ≤ h) (hd : 3 ≤ d)
    (ok : Valid z m b h c Z G) (rep : Represents ps Z) (len : ps.length ≤ n-1) :
    ps.length = n-1 ∧ ∃ r : Scale K, r.z = z ∧ r.m = m ∧ ∃ xs,
    xs.length = n-1 ∧ Nonempty (Bench r b h c Z ps xs (indices d)) := by
  obtain ⟨i,j,k,ij,ik,jk⟩ := threeAxes hd
  obtain ⟨xs,nd,all,lx⟩ := ordinaryList c
  have sh : Sheet ps Z xs c (indices d) :=
    ⟨rep,indices_nd d,indices_mem,nd,all,twoOthers i j k ij ik jk,⟨i⟩⟩
  obtain ⟨ys,_,ay⟩ := Tabulate.arrow ⟨indices d,sh.nd,sh.all⟩ ⟨c::xs,nd,all⟩
  let cap := fun y : Fin d → Fin n => b (fun i => y i ≠ c)
  let q := total cap ys
  have old : Admissible z m q h c Z G := by
    refine ⟨?_,ok.2⟩
    intro y
    obtain ⟨u,hu⟩ := ok.1 y
    obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le (leTotal cap (ay y))
    refine ⟨m^p*u,?_⟩
    rw [show q = b (fun i => y i ≠ c) + p from hp,Nat.add_comm,intPowerAdd,hz.mul,mulA,hu,hz.mul]
  have prof := arithmetic hz hm old (k:=0) hh
  rw [Int.pow_zero,hz.one] at prof
  obtain ⟨F,f,ef,g,cover⟩ := covering sh prof
  obtain ⟨lower,count,part⟩ := exclusive _ sh.nd sh.all (List.nodup_cons.mp nd).2
    (by omega : ps.length ≤ xs.length) g cover
  obtain ⟨D,u,fu,top⟩ := maximal f
  let r : Scale K := ⟨z,m,hz,hm,D,u,ef.trans fu⟩
  obtain ⟨diag,off⟩ := arEntries hz old
  exact ⟨by omega,r,rfl,rfl,xs,by omega,⟨⟨sh,fun i => (g i).lift fu,count,part,top,by omega,
    fun y => r.denom _ (ok.1 y),fun t => r.multiply h (diag t),
    fun y i j ne no => r.multiply h (off y i j ne no)⟩⟩⟩

theorem listFull {Y : Type} (a r : List Y) (nd : a.Nodup)
    (len : r.length ≤ a.length) (mem : ∀ i ∈ a, i ∈ r) :
    ∀ i ∈ r, i ∈ a := by
  intro i hi
  apply Classical.byContradiction
  intro no
  have := Strip.count (List.nodup_cons.mpr ⟨no,nd⟩ : (i::a).Nodup)
    (ys:=r) (by intro j h; rcases List.mem_cons.mp h with rfl|hj; exact hi; exact mem j hj)
  rw [List.length_cons] at this
  omega

theorem axisFullNodup {d : Nat} {slots S : List (Fin d)}
    (nd : S.Nodup) (len : S.length = slots.length)
    (sub : ∀ i ∈ S, i ∈ slots) : slots.Nodup := by
  induction slots generalizing S with
  | nil => exact .nil
  | cons i L ih =>
    have hi := listFull _ _ nd (by omega) sub i (List.mem_cons_self ..)
    have rest := nd.erase i
    have size : (S.erase i).length = L.length := by
      rw [List.length_erase_of_mem hi,len,List.length_cons]
      rfl
    have tail (k) (hk : k ∈ S.erase i) : k ∈ L := by
      obtain ⟨ki,mem⟩ := nd.mem_erase_iff.mp hk
      exact (List.mem_cons.mp (sub k mem)).resolve_left ki
    exact List.nodup_cons.mpr ⟨fun m => nd.not_mem_erase (listFull _ _ rest (by omega) tail i m),
      ih rest size tail⟩

omit [Laws K] in
theorem Bench.used {i : A} {t : X} (p : B.piv i t) : i ∈ bs.map Piece.axis := by
  have lt := B.count i
  have ne : (factors bs i).length ≠ 0 := fun h =>
    p.2 (listFull _ _ (B.fr i).nd (by omega) (B.fr i).sub _ (B.mem p.1))
  unfold factors at ne
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (show bs.filter (fun p => decide (p.axis = i)) ≠ []
    from fun eq => ne (by rw [eq]; rfl))
  obtain ⟨mem,ax⟩ := List.mem_filter.mp ha
  exact List.mem_map.mpr ⟨a,mem,of_decide_eq_true ax⟩

theorem restrictProd {S : List A} (nd : al.Nodup) (ns : S.Nodup)
    (mem : ∀ i ∈ S, i ∈ al) (f : A → K) (trivial : ∀ i ∈ al, i ∉ S → f i = 1) :
    prod f al = prod f S := by
  induction S generalizing al with
  | nil => exact prodUnit _ _ (fun i hi => trivial i hi (by simp))
  | cons i S ih =>
    obtain ⟨out,n⟩ := List.nodup_cons.mp ns
    rw [← prodPerm f (Tabulate.permErase i al (mem i (by simp))),prod,prod]
    apply congrArg (f i * ·)
    apply ih (nd.erase i) n
    · intro j hj
      have ne : j ≠ i := fun e => out (e ▸ hj)
      exact (List.mem_erase_of_ne ne).mpr (mem j (List.mem_cons_of_mem i hj))
    · intro j hj oj
      have ne : j ≠ i := fun e => nd.not_mem_erase (e ▸ hj)
      exact trivial j (List.mem_of_mem_erase hj) (by simp [ne,oj])

include B in
/-- A unit at the same label on every row forces another summand outside
mV. Only factors away from that label enter its product. -/
theorem Bench.witness (w : A → X → K)
    (kill : ∀ i, Perp (c::l) (factors bs i) (w i)) (t : X) (unit : ∀ i, w i t = 1) :
    ∃ S : List A, ∃ y, S.Nodup ∧ S ≠ [] ∧ (∀ i, i ∈ S ↔ y i ≠ t) ∧
      (∀ i, w i (y i) ≠ 0) ∧ ¬ Level s 1 (T y * prod (fun i => w i (y i)) S) := by
  apply Classical.byContradiction
  intro none
  have main := B.test w kill (fun _ => t) 1 (by
    intro y ne live
    let S := al.filter (fun i => decide (y i ≠ t))
    have ord (i) : i ∈ S ↔ y i ≠ t := by simp [S,B.sh.all]
    have eq (i) (miss : i ∉ S) : y i = t := Classical.byContradiction fun h => miss ((ord i).mpr h)
    have nd : S.Nodup := B.sh.nd.filter _
    rw [restrictProd B.sh.nd nd (fun i _ => B.sh.all i) _ (fun i _ miss => by rw [eq i miss,unit])]
    exact Classical.byContradiction fun sm =>
      none ⟨S,y,nd,fun e => ne (funext fun i => eq i (by simp [e])),ord,live,sm⟩)
  rw [prodUnit _ _ (fun i _ => unit i),mulO] at main
  exact (B.readDiagonal (q:=1) (x:=t) (g:=1) (by rwa [mulO])).proper (by decide)

structure Pick (B : Bench s b H c T bs l al) (S : List A) (y : A → X) : Prop where
  nd : S.Nodup
  non : S ≠ []
  ord : ∀ i, i ∈ S ↔ y i ≠ c
  piv : ∀ i ∈ S, B.piv i (y i)
  live : ∀ i, B.S i (y i) ≠ 0
  small : ¬ Level s 1 (T y * prod (fun i => B.S i (y i)) S)

theorem Bench.pick : ∃ S y, Pick B S y := by
  obtain ⟨S,y,nd,ne,ord,live,small⟩ := B.witness B.S B.starKill c B.starUnit
  exact ⟨S,y,nd,ne,ord,fun i hi => B.hit (by simp) ((ord i).mp hi) (live i),live,small⟩

end Layer
