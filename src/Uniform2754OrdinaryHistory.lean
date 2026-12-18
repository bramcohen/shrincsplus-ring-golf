import Alias29PinWideBridge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths
open scoped Classical
noncomputable section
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
#print axioms funded
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
