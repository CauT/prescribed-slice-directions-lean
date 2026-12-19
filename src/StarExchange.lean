import StarProbe
import StarFrame
import StarRatio

/-! A free label on every axis gives an exchange with a common pivot.
Each exchange adds a label to the union of pivot sets and loses none. -/
namespace Star
open Diagonal Diagonal.Laws Bands
open scoped Classical
variable {A X K : Type}
variable [Add K] [Mul K] [Sub K] [OfNat K 0] [OfNat K 1] [Laws K]
variable {E E₀ : K → Prop} {bs : List (Piece A X K)} {T : Tensor A X K}
variable {q d : K} {c : X} {l : List X} {al : List A}

omit [Laws K] in
theorem collect (e : Noise E) (P : (K → Prop) → A → Prop)
    (liftP : ∀ F G, Extends F G → ∀ i, P F i → P G i)
    (step : ∀ F, Noise F → Extends E F → ∀ i, ∃ G, Noise G ∧ Extends F G ∧ P G i)
    (xs : List A) : ∃ F, Noise F ∧ Extends E F ∧ ∀ i ∈ xs, P F i := by
  induction xs with
  | nil => exact ⟨E,e,.refl _,fun i hi => False.elim (List.not_mem_nil i hi)⟩
  | cons x xs ih =>
    obtain ⟨F,f,ef,old⟩ := ih
    obtain ⟨G,g,fg,new⟩ := step F f ef x
    refine ⟨G,g,ef.trans fg,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|mem
    · exact new
    · exact liftP F G fg i (old i mem)

theorem ordinary (s : Sheet bs T l c al) (h : Profile E q d c T)
    (fr : ∀ i, Frame E₀ l c (factors bs i)) (prev : Extends E₀ E)
    (x : A → X) (free : ∀ i, x i ∈ (fr i).free) (t : X)
    (others : ∀ u, u ≠ t → ∃ i, Tiny E d ((fr i).row (x i) u)) :
    Tiny E d (prod (fun i => (fr i).row (x i) t) al) := by
  refine probe s h (fun _ ha => ha) (fun i => (fr i).row (x i))
    (fun i => (fr i).kill _ (free i))
    (fun i j => prev.2 _ ((fr i).safe _ (free i) j (s.xa j))) t others ?_
  intro y _ _ _ allowed
  obtain ⟨i, hi⟩ := allowed.1
  have ne : c ≠ x i := fun eq => (List.nodup_cons.mp s.xn).1 (eq.symm ▸ (fr i).sub _ (free i))
  refine ⟨i, ?_⟩
  change Tiny E (d*q) ((fr i).row (x i) (y i))
  rw [hi, (fr i).coeff _ (List.mem_cons_of_mem _ (free i)) c
    (List.mem_cons_self ..), if_neg ne]
  exact tinyZero h.e _

/-- Fix the axis to change. If no common pivot can be exchanged,
all its candidate coefficients can be put in one proper noise set.
Testing the missed diagonal would then put one there as well. -/
theorem exchangeable (s : Sheet bs T l c al) (h : Profile E q 1 c T)
    (fr : ∀ i, Frame E l c (factors bs i)) (t : X)
    (free : ∀ i, t ∈ (fr i).free) (i : A) :
    ∃ F, Noise F ∧ Extends E F ∧ ∃ u, u ∈ l ∧ (∀ j, u ∉ (fr j).free) ∧
      ∃ a, Safe F a ∧ a * (fr i).row t u = 1 := by
  apply Classical.byContradiction
  intro bad
  let P := fun (F : K → Prop) (u : X) => u ∈ l → (∀ j, u ∉ (fr j).free) → F ((fr i).row t u)
  have step (F) (f : Noise F) (ef : Extends E F) (u : X) :
      ∃ G, Noise G ∧ Extends F G ∧ P G u := by
    have safe := ef.2 _ ((fr i).safe t (free i) u (s.xa _))
    obtain ⟨G,g,fg,small|inv⟩ := ratioChoice f _ safe
    · exact ⟨G,g,fg,fun _ _ => small⟩
    · exact ⟨G,g,fg,fun hu com => False.elim (bad ⟨G,g,ef.trans fg,u,hu,com,inv⟩)⟩
  obtain ⟨F,f,ef,small⟩ := collect h.e P (fun _ _ fg _ p hu u => fg.1 _ (p hu u)) step l
  have other (u : X) (ne : u ≠ t) : ∃ j, Tiny F 1 ((fr j).row t u) := by
    by_cases mem : ∃ j, u ∈ c :: (fr j).free
    · obtain ⟨j,hj⟩ := mem
      refine ⟨j,tinyOne.mpr ?_⟩
      rw [(fr j).coeff _ (List.mem_cons_of_mem _ (free j)) _ hj,if_neg ne]
      exact f.zero
    · have hu := (List.mem_cons.mp (s.xa u)).resolve_left
        (fun eq => mem ⟨i,List.mem_cons.mpr (.inl eq)⟩)
      exact ⟨i,tinyOne.mpr (small u hu hu (fun j hj => mem ⟨j,List.mem_cons_of_mem _ hj⟩))⟩
  have one (j : A) : (fr j).row t t = 1 := by
    have hm := List.mem_cons_of_mem c (free j)
    rw [(fr j).coeff _ hm _ hm, if_pos rfl]
  have test := ordinary s (h.extend f ef) fr ef (fun _ => t) free t other
  rw [prodUnit al _ (fun j _ => one j)] at test
  exact f.proper (tinyOne.mp test)

/-- Grow the union of pivots until it covers all ordinary labels.
The witnesses are finite. No existence theorem for valuation rings is used. -/
theorem pivotCover (s : Sheet bs T l c al) (h : Profile E q 1 c T)
    (fr : ∀ i, Frame E l c (factors bs i)) (xs : List X) :
    ∃ F, Noise F ∧ Extends E F ∧ ∃ g : ∀ i, Frame F l c (factors bs i),
      ∀ t ∈ xs, ∃ i, t ∉ (g i).free := by
  induction xs with
  | nil => exact ⟨E,h.e,.refl _,fr,fun _ ht => False.elim (List.not_mem_nil _ ht)⟩
  | cons t xs ih =>
    obtain ⟨F,f,ef,g,covered⟩ := ih
    by_cases present : ∃ i, t ∉ (g i).free
    · exact ⟨F,f,ef,g,fun x hx => (List.mem_cons.mp hx).elim (fun eq => eq.symm ▸ present)
        (covered x)⟩
    have free (i) : t ∈ (g i).free := Classical.byContradiction (fun no => present ⟨i,no⟩)
    obtain ⟨i⟩ := s.first
    obtain ⟨G,ng,fg,u,hu,common,a,sa,inv⟩ := exchangeable s (h.extend f ef) g t free i
    obtain ⟨new,mem⟩ := exchange ng ((g i).lift fg) (List.nodup_cons.mp s.xn).1
      t u (free i) hu (common i) a sa inv
    let next := fun j => if eq : j = i then (eq.symm ▸ new : Frame G l c (factors bs j))
      else (g j).lift fg
    have same : next i = new := by simp [next]
    have keep (j) (ne : j ≠ i) : (next j).free = (g j).free := by
      simp only [next,dif_neg ne,Frame.lift]
    refine ⟨G,ng,ef.trans fg,next,?_⟩
    intro x hx
    by_cases xu : x = u
    · obtain ⟨j,ji,_⟩ := s.axes i i
      exact ⟨j,by rw [keep j ji,xu]; exact common j⟩
    rcases List.mem_cons.mp hx with eq | old
    · exact ⟨i,by rw [same,mem]; exact fun h' => ((h'.resolve_left xu).1 eq)⟩
    obtain ⟨j,hj⟩ := covered x old
    by_cases ji : j = i
    · subst j
      exact ⟨i,by rw [same,mem]; exact fun h' => hj (h'.resolve_left xu).2⟩
    · exact ⟨j,by rwa [keep j ji]⟩

end Star
