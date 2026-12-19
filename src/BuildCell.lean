import BuildSpan
import LayerPower
/-! Handling one original ordinary diagonal and the lone-star term it creates. -/
namespace Layer
open Diagonal Diagonal.Laws Bands Star Strip
open scoped Classical
variable {A X K : Type} {d n : Nat}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {z : Int → K} {m : Int} {h : Nat} {c : X}
variable {b : Budget A} {o : X → A} {R : X → X → K}
variable {T U : Tensor A X K}

variable {x u : X} {i j : A} {a : Nat} {p q : K}

def Grid (z : Int → K) (m : Int) (a : Nat) (p : K) : Prop := ∃ t, z (m^a)*p=z t

theorem grid0 (hz : IntegerMap z) : Grid z m a 0 := ⟨0,by rw [mulZ,hz.zero]⟩
theorem Grid.sub (hz : IntegerMap z) (fp : Grid z m a p) (fq : Grid z m a q) :
    Grid z m a (p-q) := by
  obtain ⟨v,hv⟩ := fp
  obtain ⟨w,hw⟩ := fq
  exact ⟨v-w,by rw [distS,hv,hw,hz.sub]⟩

/-- One generator for a pivot x. At the distinguished label the entry is -p.
The ordinary negative entries have full precision. -/
noncomputable def stem (z : Int → K) (m : Int) (h : Nat) (c x : X)
    (p : K) (f : X → Prop) (u : X) :=
  if u = x then 1 else if u = c then 0-p else if f u then 0-z (m^h) else 0

noncomputable def tip (c x : X) (i : A) (p : K) (w : A → X) : K :=
  if w i = c ∧ ∀ j, j ≠ i → w j = x then 0-p else 0

/-- A pivot diagonal leaves one isolated star. All other errors from this
row are multiples of the precision, regardless of the support condition. -/
theorem SliceSpan.close {P : (A → X) → K → Prop} (hz : IntegerMap z)
    (zero : ∀ {w}, P w 0) (multi : ∀ {w u}, Multiple z (m^h) u → P w u) (xc : x ≠ c)
    {f : X → Prop} (si : SpanRow P c o R i (stem z m h c x p f))
    (handle : SliceSpan P c o R (tip c x i p)) :
    SliceSpan P c o R (atom x) := by
  let g := fun w : A → X => if ∀ k, k ≠ i → w k = x then (1:K) else 0
  have away : Away i g := by
    intro w v eq
    have iff : (∀ k, k ≠ i → w k = x) ↔ (∀ k, k ≠ i → v k = x) :=
      ⟨fun aw k ne => (eq k ne).symm.trans (aw k ne),
        fun av k ne => (eq k ne).trans (av k ne)⟩
    simp only [g,iff]
  apply (SliceSpan.sub (si g away) handle).adjust
  intro w
  by_cases e : ∀ k, k ≠ i → w k = x
  · have iff : (∀ k, w k = x) ↔ w i = x := by
      constructor
      · intro k; exact k i
      · intro wi k; by_cases ki : k = i
        · rwa [ki]
        · exact e k ki
    have e₁ : (∀ k, k ≠ i → w k = x) = True := eq_true e
    simp only [atom,iff,g,e₁,tip,stem,and_true,if_true,mulO]
    by_cases wi : w i = x
    · simp only [wi,if_true,if_neg xc,subZ,subS]
      exact zero
    simp only [if_neg wi]
    by_cases wc : w i = c
    · rw [if_pos wc,if_pos wc,subS,subS]
      exact zero
    rw [if_neg wc,if_neg wc,subZ]
    split
    · apply multi
      exact ⟨0-(0-1),by rw [Int.mul_sub, Int.mul_sub,Int.mul_zero,Int.mul_one,hz.sub,hz.sub,hz.zero]⟩
    · rw [subS]; exact zero
  · have miss : ¬∀ k, w k = x := fun eq => e (fun _ _ => eq _)
    simp only [atom,if_neg miss,g,if_neg e,tip,e,and_false,if_false,mulZ,subS]
    exact zero

theorem closeAtom (hz : IntegerMap z) (xc : x ≠ c)
    {f : X → Prop} (si : Inside z m b h c o R i (stem z m h c x p f))
    (handle : Can z m b h c o R (tip c x i p)) :
    Can z m b h c o R (atom x) :=
  SliceSpan.close hz (payZero hz) (payMulti hz) xc si handle

theorem silentAtom (hz : IntegerMap z) (xc : x ≠ c)
    {f : X → Prop} (si : Inside z m b h c o R i (stem z m h c x 0 f)) :
    Can z m b h c o R (atom x) :=
  closeAtom hz xc si (.pay (fun w => by simp only [tip,subS,ite_self]; exact payZero hz))

variable {w : A → X}
def Axes3 (A : Type) : Prop := ∀ i j : A, ∃ k, k ≠ i ∧ k ≠ j

theorem freeTip (ha : Axes3 A) (ij : i ≠ j) (xc : x ≠ c)
    (wi : w i = c) (wj : w j ≠ x) (eq : ∀ k, k ≠ i → k ≠ j → w k = x) :
    OpenCell c w := by
  obtain ⟨k,ki,kj⟩ := ha i j
  have wk := eq k ki kj
  have nk : w k ≠ c := fun e => xc (wk.symm.trans e)
  refine ⟨⟨k,i,fun e => nk (e.trans wi)⟩,⟨i,wi⟩,?_⟩
  intro l wl t tc same
  by_cases li : l = i
  · subst l; exact wj ((same j (Ne.symm ij)).trans ((same k ki).symm.trans wk))
  · exact tc ((same i (Ne.symm li)).symm.trans wi)

omit [Laws K] [Add K] [Sub K] [OfNat K 0] [OfNat K 1] in
theorem payTip (ha : Axes3 A) (ij : i ≠ j) (xc : x ≠ c)
    (wi : w i = c) (wj : w j ≠ x) (eq : ∀ k, k ≠ i → k ≠ j → w k = x)
    (n : w j ≠ c) (grid : Grid z m (one b i) p) :
    Pay z m b h c w p := by
  have set : (fun k => w k ≠ c) = (fun k => k ≠ i) := by
    funext k; apply propext
    refine ⟨fun nk e => nk ((congrArg w e).trans wi),?_⟩
    intro ki
    by_cases kj : k = j
    · rwa [kj]
    exact fun e => xc ((eq k ki kj).symm.trans e)
  exact ⟨by rw [set]; exact grid,fun no => False.elim (no (freeTip ha ij xc wi wj eq))⟩

omit [Laws K] [Add K] [Sub K] [OfNat K 0] [OfNat K 1] in
theorem payTwin (ha : Axes3 A) (ij : i ≠ j) (xc : x ≠ c)
    (wi : w i = c) (wj : w j = c) (eq : ∀ k, k ≠ i → k ≠ j → w k = x)
    (grid : Grid z m (two b i j) p) :
    Pay z m b h c w p := by
  have set : (fun k => w k ≠ c) = (fun k => k ≠ i ∧ k ≠ j) := by
    funext k; apply propext
    exact ⟨fun nk => ⟨fun e => nk ((congrArg w e).trans wi),fun e => nk ((congrArg w e).trans wj)⟩,
       fun ⟨ki,kj⟩ e => xc ((eq k ki kj).symm.trans e)⟩
  exact ⟨by rw [set]; exact grid,fun no =>
    False.elim (no (freeTip ha ij xc wi (fun e => xc (e.symm.trans wj)) eq))⟩

/-- Two generators cancel an isolated star. Only three kinds of
remaining cells require a budget check. -/
theorem SliceSpan.cancelPair {P : (A → X) → K → Prop}
    (zero : ∀ {w}, P w 0) (minus : ∀ {w u v}, P w u → P w v → P w (u-v))
    (ij : i ≠ j) (xc : x ≠ c) {E F : X → K}
    (left : SpanRow P c o R j E) (right : SpanRow P c o R i F) (ex : E x = 0-p)
    (first : ∀ {w}, w i = c → w j ≠ x → (∀ k, k ≠ i → k ≠ j → w k = x) → w j ≠ c → P w (E (w j)))
    (second : ∀ {w}, w j = c → (∀ k, k ≠ j → k ≠ i → w k = x) → w i ≠ c → P w (F (w i)))
    (both : ∀ {w}, w i = c → w j = c → (∀ k, k ≠ i → k ≠ j → w k = x) → P w (E c - F c)) :
    SliceSpan P c o R (tip c x i p) := by
  let test := fun w : A → X => ∀ k, k ≠ i → k ≠ j → w k = x
  let g := fun w => if w i = c ∧ test w then (1:K) else 0
  let l := fun w => if w j = c ∧ test w then (1:K) else 0
  have ag : Away j g := by
    intro y v r
    have eq : test y ↔ test v :=
      ⟨fun q k ki kj => (r _ kj).symm.trans (q _ ki kj),
        fun q k ki kj => (r _ kj).trans (q _ ki kj)⟩
    simp only [g,eq,r i ij]
  have al : Away i l := by
    intro y v r
    have eq : test y ↔ test v :=
      ⟨fun q k ki kj => (r _ ki).symm.trans (q _ ki kj),
        fun q k ki kj => (r _ ki).trans (q _ ki kj)⟩
    simp only [l,eq,r j ij.symm]
  apply (SliceSpan.sub (left g ag) (right l al)).adjust
  intro w
  have tipRel : (∀ k, k ≠ i → w k = x) ↔ w j = x ∧ test w := by
    refine ⟨fun aw => ⟨aw _ ij.symm,fun k ki _ => aw k ki⟩,?_⟩
    rintro ⟨wj,ok⟩ k ki
    by_cases kj : k = j
    · rwa [kj]
    exact ok k ki kj
  by_cases ok : test w
  case neg =>
    simp only [tip,tipRel,g,l,ok,and_false,if_false,mulZ,subS]
    exact zero
  simp only [tip,tipRel,g,l,eq_true ok,and_true]
  by_cases wi : w i = c
  · simp only [wi, true_and,if_true,mulO]
    by_cases wj : w j = c
    · simp only [wj,if_true,mulO,if_neg xc.symm]
      exact minus zero (both wi wj ok)
    simp only [if_neg wj,mulZ,subZ]
    by_cases wjx : w j = x
    · simp only [wjx,if_true,ex,subS]; exact zero
    rw [if_neg wjx]
    exact minus zero (first wi wjx ok wj)
  simp only [wi,false_and,if_false,mulZ]
  by_cases wj : w j = c
  · simp only [if_pos wj,mulO]
    exact minus zero (minus zero (second wj (fun k kj ki => ok k ki kj) wi))
  rw [if_neg wj,mulZ,subS,subS]
  exact zero

/-- At an ordinary row t a receiving column produces the desired
lone star. The opposite column cancels a double star if it is expensive. -/
theorem pairedTip (hz : IntegerMap z) (ha : Axes3 A) (ij : i ≠ j) (xc : x ≠ c)
    {E F : X → K} (left : Inside z m b h c o R j E)
    (right : Inside z m b h c o R i F)
    (ex : E x = 0-p) (fx : F x = 0)
    (ge : ∀ t, t ≠ c → Grid z m (one b i) (E t))
    (gf : ∀ t, t ≠ c → Grid z m (one b j) (F t))
    (pair : Grid z m (two b i j) (E c - F c)) :
    Can z m b h c o R (tip c x i p) := by
  apply SliceSpan.cancelPair (payZero hz) (Pay.sub hz) ij xc left right ex
  · exact fun wi wjx ok wj => payTip ha ij xc wi wjx ok wj (ge _ wj)
  · intro w wj ok wi
    by_cases wix : w i = x
    · rw [wix,fx]; exact payZero hz
    exact payTip ha ij.symm xc wj wix ok wi (gf _ wi)
  · exact fun wi wj ok => payTwin ha ij xc wi wj ok pair

theorem SpanRow.scaled {P : (A → X) → K → Prop} (hz : IntegerMap z) (hm : 2 ≤ m) (t : Int)
    (ok : (h:Int) - a ≤ t) {y : X} (yc : y ≠ c) (xy : x ≠ y) (xc : x ≠ c)
    {f : X → Prop} (si : SpanRow P c o R j (stem z m h c y p f)) :
    ∃ L, SpanRow P c o R j L ∧
      (∀ u, u ≠ c → Grid z m a (L u)) ∧
      L x = (if f x then 0-powZ z m t else 0) ∧
      L c = 0-powZ z m (t-h)*p := by
  refine ⟨_,si.scale (powZ z m (t-h)),?_,?_,?_⟩
  · intro u uc
    unfold stem
    have g : Grid z m a (powZ z m (t-h)) :=
      powZ_den hz hm (by omega)
    split
    · rw [mulO]; exact g
    split
    · rw [distS,mulZ,← powZ_nat hz hm, powZ_mul hz hm,
        show t-h+h=t by omega]
      exact Grid.sub hz (grid0 hz) (powZ_den hz hm (by omega))
    rw [mulZ]; exact grid0 hz
  · unfold stem
    rw [if_neg xy,if_neg xc]
    split
    · rw [distS,mulZ,← powZ_nat hz hm,powZ_mul hz hm,show t-h+h=t by omega]
    rw [mulZ]
  · simp only [stem,if_neg yc.symm,if_true,distS,mulZ]

/-- Reading a scaled row. Only the star entry can exceed the receiving
single-star budget, and its coefficient is given explicitly below. -/
theorem scaledHit (hz : IntegerMap z) (hm : 2 ≤ m) (t : Nat)
    (ok : delta b h i ≤ t) {y : X} (yc : y ≠ c) (xy : x ≠ y) (xc : x ≠ c)
    {f : X → Prop} (si : Inside z m b h c o R j (stem z m h c y p f)) :
    ∃ L, Inside z m b h c o R j L ∧
      (∀ u, u ≠ c → Grid z m (one b i) (L u)) ∧
      L x = (if f x then 0-powZ z m t else 0) ∧
      L c = 0-powZ z m ((t:Int)-h)*p :=
  SpanRow.scaled hz hm t (by unfold delta at ok; omega) yc xy xc si

/-- Spare direction or a neighbour meeting the two-star cost. -/
theorem plainTip (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A)
    (ij : i ≠ j) {t : Nat} (ok : delta b h i ≤ t)
    {y : X} (yc : y ≠ c) (xy : x ≠ y) (xc : x ≠ c)
    {f : X → Prop} (hit : f x) (si : Inside z m b h c o R j (stem z m h c y p f))
    (cost : p = 0 ∨ ∃ t' : Nat, p = powZ z m t' ∧ h ≤ t + t' + two b i j) :
    Can z m b h c o R (tip c x i (powZ z m t)) := by
  obtain ⟨L,li,lg,lx,lc⟩ := scaledHit hz hm t ok yc xy xc si
  rw [if_pos hit] at lx
  apply pairedTip hz ha ij xc li (Inside.zero hz i) lx rfl lg (fun _ _ => grid0 hz)
  rw [lc,subZ]
  apply Grid.sub hz (grid0 hz)
  rcases cost with eq|⟨t',eq,le⟩
  · rw [eq,mulZ]; exact grid0 hz
  · rw [eq,powZ_mul hz hm]; exact powZ_den hz hm (by omega)

/-- In the same-axis spare construction use the difference of the two
rows at the repeated axis. The star part drops out. -/
theorem forkTip (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A)
    (ij : i ≠ j) {t : Nat} (ok : delta b h i ≤ t)
    {y y' : X} (yc : y ≠ c) (xy : x ≠ y) (xc : x ≠ c)
    (yc' : y' ≠ c) (xy' : x ≠ y')
    {f f' : X → Prop} (hit : f x) (miss : ¬ f' x)
    (si : Inside z m b h c o R j (stem z m h c y p f))
    (si' : Inside z m b h c o R j (stem z m h c y' p f')) :
    Can z m b h c o R (tip c x i (powZ z m t)) := by
  obtain ⟨L,li,lg,lx,lc⟩ := scaledHit hz hm t ok yc xy xc si
  obtain ⟨J,ji,jg,jx,jc⟩ := scaledHit hz hm t ok yc' xy' xc si'
  rw [if_pos hit] at lx
  rw [if_neg miss] at jx
  apply pairedTip hz ha ij xc (li.sub ji) (Inside.zero hz i) _ rfl
    (fun u hu => Grid.sub hz (lg u hu) (jg u hu)) (fun _ _ => grid0 hz)
  · rw [lc,jc,subS,subS]; exact grid0 hz
  · rw [lx,jx,subZ]

/-- In the opposite direction the two double-star entries have exactly
equal coefficients, so no condition on that denominator is needed. -/
theorem crossTip (hz : IntegerMap z) (hm : 2 ≤ m) (ha : Axes3 A)
    (ij : i ≠ j) {t s : Nat} (ok : delta b h i ≤ t) (ok' : delta b h j ≤ s)
    {y y' : X} (yc : y ≠ c) (xy : x ≠ y) (xc : x ≠ c)
    (yc' : y' ≠ c) (xy' : x ≠ y')
    {f f' : X → Prop} (hit : f x) (miss : ¬ f' x)
    (si : Inside z m b h c o R j (stem z m h c y (powZ z m s) f))
    (si' : Inside z m b h c o R i (stem z m h c y' (powZ z m t) f')) :
    Can z m b h c o R (tip c x i (powZ z m t)) := by
  obtain ⟨L,li,lg,lx,lc⟩ := scaledHit hz hm t ok yc xy xc si
  obtain ⟨J,ji,jg,jx,jc⟩ := scaledHit hz hm s ok' yc' xy' xc si'
  rw [if_pos hit] at lx
  rw [if_neg miss] at jx
  apply pairedTip hz ha ij xc li ji lx jx lg jg
  rw [lc,jc,powZ_mul hz hm,powZ_mul hz hm,show (t:Int)-h+s=s-h+t by omega,subS]
  exact grid0 hz

/-- Assign exactly one generator to each ordinary label. The starred
diagonal and the isolated tips are the only model-specific obligations. -/
theorem SliceSpan.seeds {P : (A → X) → K → Prop}
    {S : List A} {x : A → X} (hz : IntegerMap z)
    (zero : ∀ {w}, P w 0) (multi : ∀ {w u}, Multiple z (m^h) u → P w u)
    (v : A → K) {f : A → X → Prop}
    (xc : ∀ i ∈ S, x i ≠ c) (place : ∀ i ∈ S, o (x i) = i)
    (y : X) (p : K) (g : X → Prop) (spare : ∀ i ∈ S, x i ≠ y)
    (pay : ∀ R, (∀ i ∈ S, SpanRow P c o R i (stem z m h c (x i) (v i) (f i))) →
      (y ≠ c → SpanRow P c o R (o y) (stem z m h c y p g)) →
      SliceSpan P c o R (atom c) ∧
      (∀ i ∈ S, SliceSpan P c o R (tip c (x i) i (v i))) ∧
      (y ≠ c → SliceSpan P c o R (tip c y (o y) p))) :
    ∃ R, ∀ u, SliceSpan P c o R (atom u) := by
  let R : X → X → K := fun u =>
    if u = y then stem z m h c y p g else
    if o u ∈ S ∧ x (o u) = u then stem z m h c u (v (o u)) (f (o u)) else
    stem z m h c u 0 (fun _ => False)
  have act : ∀ i ∈ S, SpanRow P c o R i (stem z m h c (x i) (v i) (f i)) := by
    intro i hi
    have eq : R (x i) = stem z m h c (x i) (v i) (f i) := by
      simp only [R,if_neg (spare i hi), place i hi,hi,and_self,if_true]
    rw [← eq]
    exact .seed _ (xc i hi) (place i hi)
  have extra (hy : y ≠ c) : SpanRow P c o R (o y) (stem z m h c y p g) := by
    have eq : R y = stem z m h c y p g := by simp only [R,if_true]
    rw [← eq]
    exact .seed _ hy rfl
  obtain ⟨star,work,side⟩ := pay R act extra
  refine ⟨R,?_⟩
  intro u
  by_cases uc : u = c
  · subst u; exact star
  by_cases uy : u = y
  · subst u; exact SliceSpan.close hz zero multi uc (extra uc) (side uc)
  by_cases ax : o u ∈ S ∧ x (o u) = u
  · have main := SliceSpan.close hz zero multi (xc _ ax.1) (act _ ax.1) (work _ ax.1)
    rwa [ax.2] at main
  have eq : R u = stem z m h c u 0 (fun _ => False) := by
    simp only [R,if_neg uy,if_neg ax]
  apply SliceSpan.close hz zero multi uc (p:=0) (f:=fun _ => False) (i:=o u)
  · rw [← eq]; exact .seed _ uc rfl
  exact .pay (fun w => by simp only [tip,subS,ite_self]; exact zero)

end Layer
