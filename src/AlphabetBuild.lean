import AlphabetCount
import BuildCell

/-! Restore one exceptional letter at a time. The diagonal correction and
the change in the exceptional word have a common first factor. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat}

noncomputable def alphabetPoint (K : Type) [OfNat K 0] [OfNat K 1] (x u : X) : K :=
  if u = x then 1 else 0

private def omitAt (i : A) (w : A → X) (j : {k // k ≠ i}) := w j

private theorem alphabetSplit (i : A) (u w : A → X) :
    alphabetPoint K u w =
      alphabetPoint K (u i) (w i) * alphabetPoint K (omitAt i u) (omitAt i w) := by
  have iff : w = u ↔ w i = u i ∧ omitAt i w = omitAt i u := by
    refine ⟨by rintro rfl; exact ⟨rfl,rfl⟩,fun h => funext fun j => ?_⟩
    by_cases e : j = i
    · rw [e]; exact h.1
    exact congrFun h.2 ⟨j,e⟩
  by_cases e : w i = u i <;> simp [alphabetPoint,iff,e,mulC (0:K),mulC (1:K),mulZ,mulO]

private theorem alphabetMerge (x t u v r p D : K) :
    (x-r*t)*(u-p*v)+r*(t*u)+(D-(p*r)*(t*v)) = (x*u+D)-p*(x*v) := by
  have f (z : K) : (x-r*t)*z = x*z-r*(t*z) := by
    rw [mulC _ z,distS,mulC z x,mulC z _,mulA]
  have plus (a b c : K) : a-b+c = a+c-b := by
    simpa only [addZ,subZ] using (cross a c b 0).symm
  rw [distS,f,swap (x-r*t) p,f,distS,← mulA p r,plus,subAdd,← cross,subAdd]

/-- Place each additional diagonal entry on its own prescribed axis. -/
theorem alphabetPad (extra : List X) {slots : List A} (len : slots.length = extra.length) :
    Realizes slots (fun w => total (fun x => alphabetPoint K (fun _ => x) w) extra) := by
  induction extra generalizing slots with
  | nil => exact ⟨[],(List.eq_nil_of_length_eq_zero len).symm,fun _ => rfl⟩
  | cons x xs ih =>
    obtain _ | ⟨i,l⟩ := slots
    · contradiction
    obtain ⟨bs,axes,rep⟩ := ih (slots:=l) (by simpa using len)
    let a := fun _ : A => x
    let g := fun w => alphabetPoint K (omitAt i a) (omitAt i w)
    have ag : Away i g := fun _ _ e => congrArg (alphabetPoint K (omitAt i a))
      (funext fun j => e j j.2)
    refine ⟨⟨i,alphabetPoint K x,g,ag⟩::bs,by rw [List.map_cons,axes],?_⟩
    intro w
    dsimp only
    rw [total,total,alphabetSplit i a]
    exact congrArg (alphabetPoint K x (w i) * g w + ·) (rep w)

/-- Insert each selected axis with its own exponent and retain any
additional diagonal entries already represented by the trailing slices. -/
theorem alphabetWeighted [DecidableEq A] (hz : IntegerMap z) (hm : 2 ≤ m)
    (h : Nat) (u : A → Nat) (S : List A) (nd : S.Nodup) (hu : ∀ i ∈ S, h ≤ u i)
    (t : X) (y : A → X) {extra : List X} {slots : List A}
    (pad : Realizes slots (fun w => total (fun x => alphabetPoint K (fun _ => x) w) extra)) :
    ∃ Z G : Tensor A X K, Realizes (S ++ slots) Z ∧ (∀ w, Multiple z (m^h) (G w)) ∧
      (∀ w, G w = total (fun i =>
        z (m^u i) * alphabetPoint K (put (fun _ => y i) i t) w) S) ∧
      ∀ w, Z w + G w = total (fun x => alphabetPoint K (fun _ => x) w) (t :: (S.map y ++ extra)) -
        powZ z m (-(↑(total u S):Int)) * alphabetPoint K (fun i => if i ∈ S then y i else t) w := by
  induction S with
  | nil =>
    refine ⟨_,fun _ => 0,pad,fun _ => ⟨0,by rw [Int.mul_zero,hz.zero]⟩,fun _ => rfl,?_⟩
    have step (x y : K) : x+y-x = y := by rw [addC,addSub]
    simp [total,powZ_zero hz hm,mulC (1:K),mulO,addZ,step]
  | cons i S ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨Z,G,⟨bs,axes,rep⟩,mult,err,eq⟩ := ih tail (fun j hj => hu j (List.mem_cons_of_mem _ hj))
    let v := fun j => if j ∈ S then y j else t
    let v' := fun j => if j ∈ i::S then y j else t
    let p := powZ z m (-(↑(total u (i::S)):Int))
    let r := z (m^u i)
    have scale : powZ z m (-(↑(total u S):Int)) = p*r := by
      dsimp only [p,r]
      rw [← powZ_nat hz hm,powZ_mul hz hm,total]
      exact congrArg (powZ z m) (by omega)
    let a := fun _ : A => y i
    let f := fun x => alphabetPoint K (y i) x - r * alphabetPoint K t x
    let core := fun u => alphabetPoint K (omitAt i a) u - p * alphabetPoint K (omitAt i v) u
    let g := fun w => core (omitAt i w)
    have ag : Away i g := fun _ _ e => congrArg core (funext fun j => e j j.2)
    refine ⟨fun w => f (w i) * g w + Z w,fun w => r * alphabetPoint K (put a i t) w + G w,
      ⟨⟨i,f,g,ag⟩::bs,by rw [List.map_cons,axes,List.cons_append],
        fun w => congrArg (f (w i)*g w + ·) (rep w)⟩,
      ?_,fun w => congrArg (r * alphabetPoint K (put a i t) w + ·) (err w),?_⟩
    · intro w
      obtain ⟨k,hk⟩ := mult w
      dsimp only [alphabetPoint]
      split
      · obtain ⟨q,hq⟩ := powZ_mult hz hm
          (show (h:Int) ≤ u i from Int.ofNat_le.mpr (hu i (List.mem_cons_self ..)))
        rw [powZ_nat hz hm] at hq
        exact ⟨q+k,by rw [Int.mul_add,hz.add,mulO,hk,← hq]⟩
      · rw [mulZ,addC,addZ]; exact mult w
    intro w
    have order (a b c : K) : a+(b+c) = b+(a+c) := by rw [← addA,addC a b,addA]
    have omitPut : omitAt i (put a i t) = omitAt i a := funext fun j => if_neg j.2
    have omitHead : omitAt i v' = omitAt i v := by
      funext j; simp [omitAt,v,v',j.2]
    dsimp only [f,g,core]
    rw [shuffle,eq,scale,List.map_cons,List.cons_append,total,total,total,order,
        alphabetSplit i (put a i t),alphabetSplit i v,alphabetSplit i a,alphabetSplit i v',
        omitPut,omitHead]
    simp [v',v,fresh,p,put,a,alphabetMerge]

/-- Uniform exponents with no additional diagonal entries. -/
theorem alphabetInsert (hz : IntegerMap z) (hm : 2 ≤ m) (h : Nat)
    (S : List A) (nd : S.Nodup) (t : X) (y : A → X) (out : ∀ i, i ∉ S → y i = t) :
    ∃ Z G : Tensor A X K, Realizes S Z ∧ (∀ w, Multiple z (m^h) (G w)) ∧
      ∀ w, Z w + G w = total (fun x => alphabetPoint K (fun _ => x) w) (t :: S.map y) -
        powZ z m (-(↑(S.length*h):Int)) * alphabetPoint K y w := by
  have same : (fun i => if i ∈ S then y i else t) = y := by
    funext i; by_cases e : i ∈ S <;> simp [e]
    exact (out i e).symm
  obtain ⟨Z,G,real,mult,_,eq⟩ := alphabetWeighted hz hm h (fun _ => h)
    S nd (fun _ _ => Nat.le_refl _) t y (alphabetPad [] (slots:=[]) rfl)
  simp only [List.append_nil,same,graphConstTotal,Nat.mul_comm h] at real eq
  exact ⟨Z,G,real,mult,eq⟩

/-- A fitting word gives a decomposition in the prescribed order.
Its only possible off-diagonal coefficient in Z + G is -m^(-Nh). -/
theorem alphabetBuild {slots : List (Fin d)} {W : (Fin d → Fin n) → Prop}
    {b : (Fin d → Fin n) → Nat}
    (hz : IntegerMap z) (hm : 2 ≤ m) (hd : 3 ≤ d) (hn : 3 ≤ n)
    (len : slots.length = n-1) (fit : AlphabetFit W b h slots) :
    ∃ Z G : Tensor (Fin d) (Fin n) K,
      AlphabetSupport z m W b h Z G ∧ Realizes slots Z := by
  obtain ⟨nd,y,allowed,surj,⟨t,ord⟩,cost⟩ := fit
  obtain ⟨uniq,all⟩ := alphabetLabels len ord surj
  obtain ⟨Z,G,real,mult,eq⟩ := alphabetInsert hz hm h slots nd t y
    (fun i hi => Classical.byContradiction fun ne => hi ((ord i).mpr ne))
  let start : Fin d := ⟨0,by omega⟩
  have formula (w) : Z w + G w = alphabetPoint K (fun _ => w start) w -
      powZ z m (-(↑(slots.length*h):Int)) * alphabetPoint K y w := by
    rw [eq,uniqueSum _ uniq _ (all (w start)) _]
    exact fun x ne => if_neg (fun same => ne (congrFun same start).symm)
  refine ⟨Z,G,⟨mult,?_,?_⟩,real⟩
  · intro x
    have diff : (fun _ : Fin d => x) ≠ y := by
      obtain ⟨a,b,c,ab,ac,bc⟩ := threeAxes hn
      obtain ⟨u,ne,_⟩ := twoOthers a b c ab ac bc x x
      obtain ⟨i,hi⟩ := surj u
      exact fun e => ne (hi.symm.trans (congrFun e.symm i))
    rw [formula,alphabetPoint,alphabetPoint,if_pos rfl,if_neg diff,mulZ,subZ]
  · intro w i j ne live
    have off : w ≠ (fun _ => w start) := fun e => ne
      ((congrFun e i).trans (congrFun e j).symm)
    rw [formula,alphabetPoint,if_neg off,alphabetPoint] at live ⊢
    by_cases same : w = y
    · subst w
      rw [if_pos rfl,mulO]
      exact ⟨allowed,surj,Grid.sub hz (grid0 hz) (powZ_den hz hm (by omega))⟩
    exact False.elim (live (by rw [if_neg same,mulZ,subS]))

end Layer
