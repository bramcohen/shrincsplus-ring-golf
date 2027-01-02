import Alias29PinWideBridge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

section
set_option maxHeartbeats 1900000
set_option maxRecDepth 12000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {g : H → Status}

abbrev Plan (H : Type) := H → Option Wide.Ticket
def subplan (i o : Plan H) := ∀ j t, i j = some t → o j = some t

/-- Only the retained tickets have to be charged. The same retained
    assignment can cover many different physical rosters. -/
structure Menu (q z : ℕ) (r : H → Run) (x : Row H 8) where
  choices : Finset (Plan H × ℚ)
  low : ∀ e ∈ choices, 0 ≤ e.2
  dark : ∀ e ∈ choices, ∀ j t, e.1 j = some t → r j = .dark
  cover : ∀ o, approved 32 q z (deficient r 8 x) r o →
    1 ≤ ∑ e ∈ choices, if subplan e.1 o then e.2 else 0

variable {q z u : ℕ} {key : X → Fin u} {M N : H → ℚ} {V : H → Finset X}
    {r : H → Run} {m : H → Bool} {T : ℕ → ℕ → ℚ} {x : Row H 8}

def charge (u : ℕ) (T : ℕ → ℕ → ℚ) (v : H → Status) (A : Menu q z r x) :=
  max 0 (∑ e ∈ A.choices, e.2 * billable v u e.1 T)

theorem selected [DecidableEq X] (A : Menu q z r x)
    (model : ∀ j,∀ y ∈ V j,Models (p y) w 32 (r j)) :
    (∑ a ∈ Fintype.piFinset V,
      Masks.ind (permits (p ∘ a) w 32 q z (fun d => d ∈ loss (p ∘ a) w 8 x)) *
        finalValue w (p ∘ a)) ≤
    ∑ e ∈ A.choices, e.2 *
      ∑ a ∈ Fintype.piFinset (reserve p V w e.1), finalValue w (p ∘ a) := by
  let B := fun e : Plan H × ℚ => Fintype.piFinset (reserve p V w e.1)
  let L := Fintype.piFinset V
  let F := fun a : H → X => finalValue w (p ∘ a)
  have sub (e) : B e ⊆ L := fun a h =>
    Fintype.mem_piFinset.mpr fun j => (mem_filter.mp (Fintype.mem_piFinset.mp h j)).1
  have rewriteSum (e) : (∑ a ∈ B e,F a) =
      ∑ a ∈ L, if a ∈ B e then F a else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub e)]
  change _ ≤ ∑ e ∈ A.choices, e.2 * ∑ a ∈ B e,F a
  simp_rw [rewriteSum,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro a ha
  have nn : 0 ≤ F a := finalNN ..
  unfold Masks.ind
  split
  · rename_i h
    obtain ⟨o,ok,hit⟩ := approve (a:=p ∘ a) (w:=w) (r:=r) x
      (fun j => model j _ (Fintype.mem_piFinset.mp ha j)) h
    refine (mul_le_mul_of_nonneg_right (A.cover o ok) nn).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro e he
    split
    · rename_i l
      have mem : a ∈ B e := reserveMem ha (fun j t ht => hit j t (l j t ht))
      rw [if_pos mem]
    rw [zero_mul]
    exact mul_nonneg (A.low _ he) (by split <;> first | exact nn | exact le_rfl)
  rw [zero_mul]
  exact sum_nonneg fun e he => mul_nonneg (A.low _ he) (by split <;> first | exact nn | exact le_rfl)

theorem funded [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (S j) 8 (M j) (g j))
    (sub : ∀ j,V j ⊆ S j) (ne : ∀ j,(V j).Nonempty)
    (model : ∀ j,∀ y ∈ V j,Models (p y) w 32 (r j))
    (next : ∀ j,Paired.History p key w (V j) 9 (N j) (plainAfter g 8 r m j))
    (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h)
    (menus : ∀ y : Row H 8, Menu q z r y) :
    (∑ a ∈ Fintype.piFinset V,portion (p ∘ a) w 8 q z * finalValue w (p ∘ a)) ≤
      (∏ j,N j)*avg (fun y => charge u T (plainAfter g 8 r m) (menus y)) := by
  simp only [portion,←avgRight,←sumAvg8,←avgTimes]
  apply avgMono
  intro y
  have nz (j) := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (next j))
  refine (selected (menus y) model).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (le_max_right ..) (prod_nonneg fun j _ => nz j)))
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (reservedCost hu hw old sub ne (m:=m)
    (r:=fun j => .plain (r j)) (fun j a ha => ⟨model j a ha,trivial⟩)
      next e.1 ((menus y).dark e he) T cap) ((menus y).low e he)
end

variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {r : H → Run} {x : Row H 8}

def grant (q z : ℕ) (r : H → Run) (x : Row H 8) : Menu q z r x where
  choices := {(fun _ => none,1)}
  low := by simp
  dark := by simp
  cover := by intro o _; simp [subplan]

def firstLoss (D : Fin 4 → Prop) : List (Fin 4) → Option (Fin 4)
  | [] => none
  | d::ds => if D d then some d else firstLoss D ds

omit [Fintype H] in
theorem extract {A : Finset H} {o : Plan H} {D : Fin 4 → Prop} {d : Fin 4}
    (ds : List (Fin 4)) (h : requests 32 q z D ds A o) (e : firstLoss D ds = some d) :
    ∃ V t, Part 32 q z d A.card V t ∧ ∀ j ∈ V, o j = some (t j) := by
  induction ds with
  | nil => simp [firstLoss] at e
  | cons i ds ih =>
    rw [firstLoss] at e
    rw [requests] at h
    by_cases b : D i
    · rw [if_pos b] at h e
      cases e
      obtain ⟨V,t,_,_,p,_,rfl⟩ := h
      exact ⟨V,t,p,fun j hj => if_pos hj⟩
    rw [if_neg b] at h e
    exact ih h e

theorem clipSum {V : Finset H} (f : H → ℕ) (c : ℕ) (h : c ≤ ∑ j ∈ V,f j) :
    c ≤ ∑ j ∈ V,min (f j) c := by
  by_cases e : ∀ j ∈ V, f j ≤ c
  · exact h.trans_eq (sum_congr rfl fun j hj => (min_eq_left (e j hj)).symm)
  push Not at e
  obtain ⟨j,hj,m⟩ := e
  exact (min_eq_right m.le).symm.le.trans
    (single_le_sum (f:=fun i => min (f i) c) (fun _ _ => Nat.zero_le _) hj)

/-- Enumerate offsets first, then deduplicate the ticket classes. -/
def catalogue (d : Fin 4) (J : ℕ) : Finset Wide.Ticket :=
  (univ : Finset (Fin 9)).biUnion fun j =>
    if j.val ≤ J then
      ((Icc (0:ℤ) (Geometry.size j.val/2)).image fun a =>
        (⟨d,j.val,Wave.amount 512 10 j.val a - 2,by omega⟩ : Wide.Ticket))
    else ∅

theorem listed (d : Fin 4) (J : ℕ) (t : Wide.Ticket) (e : t.d=d)
    (l : t.j ≤ J) (a : (options 8 t.j t.n).Nonempty) : t ∈ catalogue d J := by
  obtain ⟨y,hy⟩ := a
  obtain ⟨lo,eq⟩ := mem_filter.mp hy
  have ht := t.small
  refine mem_biUnion.mpr ⟨⟨t.j,by omega⟩,mem_univ _,?_⟩
  rw [if_pos l]
  refine mem_image.mpr ⟨y,lo,?_⟩
  cases t
  simp_all

def takeOne (J k : ℕ) (j : H) (t : Wide.Ticket) : Plan H × ℚ :=
  (fun i => if i=j then some t else none, (min (t.credit J) k : ℕ) / (k:ℚ))

def offers (J k : ℕ) (r : H → Run) (d : Fin 4) :=
  (univ.filter fun j => r j = .dark).biUnion fun j =>
    (catalogue d J).image (takeOne J k j)

theorem fraction (J k : ℕ) {d : Fin 4} {o : Plan H} {V : Finset H} {t : H → Wide.Ticket}
    (pos : 0 < k) (h : k ≤ ∑ j ∈ V,(t j).credit J)
    (inc : ∀ j ∈ V, takeOne J k j (t j) ∈ offers J k r d)
    (hit : ∀ j ∈ V, o j = some (t j)) :
    1 ≤ ∑ e ∈ offers J k r d, if subplan e.1 o then e.2 else 0 := by
  let F := fun j => takeOne J k j (t j)
  let B := V.image F
  have sub : B ⊆ offers J k r d := image_subset_iff.mpr inc
  have inj : Function.Injective F := by
    intro i j eq
    have h := congrArg (fun b : Plan H × ℚ => b.1 i) eq
    by_contra bad
    simp [F,takeOne,bad] at h
  refine le_trans (b:=∑ e ∈ B,if subplan e.1 o then e.2 else 0) ?_
    (sum_le_sum_of_subset_of_nonneg sub ?_)
  · unfold B
    rw [sum_image inj.injOn]
    have l : (1:ℚ) ≤ (∑ j ∈ V,(min ((t j).credit J) k : ℕ) : ℕ) / (k:ℚ) := by
      rw [le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast clipSum (fun j => (t j).credit J) k h
    rw [Nat.cast_sum,sum_div] at l
    refine l.trans_eq (sum_congr rfl ?_)
    intro j hj
    have eq : subplan (F j).1 o := by
      intro i a ha
      simp only [F,takeOne] at ha
      split at ha
      · rename_i u
        subst i
        cases ha
        exact hit j hj
      contradiction
    rw [if_pos eq]
    rfl
  intro e he _
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
  obtain ⟨u,_,rfl⟩ := mem_image.mp hj
  split
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact le_rfl

def used (r : H → Run) := (univ.filter fun j => r j ≠ .dark).card

def slot (q z : ℕ) (r : H → Run) (x : Row H 8) (d : Fin 4)
    (e : firstLoss (deficient r 8 x) [0,1,2,3] = some d)
    (pos : 0 < invoice q z 32 d (used r)) : Menu q z r x where
  choices := offers (depth 32 d (used r)) (invoice q z 32 d (used r)) r d
  low := by
    intro i hi
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hj
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  dark := by
    intro i hi
    obtain ⟨j,hj,ha⟩ := mem_biUnion.mp hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    intro l t he
    simp only [takeOne] at he
    split at he
    · rename_i h; exact h.symm ▸ (mem_filter.mp hj).2
    contradiction
  cover := by
    intro o ho
    obtain ⟨V,t,m,hit⟩ := extract _ ho.1 e
    apply fraction _ _ pos m.1 _ hit
    intro j hj
    obtain ⟨a,b,c,_⟩ := m.2 j hj
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,ho.2 j _ (hit j hj)⟩,
      mem_image.mpr ⟨t j,listed _ _ _ a b c,rfl⟩⟩

def fractional (q z : ℕ) (r : H → Run) (x : Row H 8) : Menu q z r x :=
  match e : firstLoss (deficient r 8 x) [0,1,2,3] with
  | none => grant q z r x
  | some d => if h : 0 < invoice q z 32 d (used r) then slot q z r x d e h else grant q z r x
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
