import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.SuccPred
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
noncomputable section
variable {α : Type} [DecidableEq α]

/-- Selecting n distinct slots. The order of these slots is immaterial. -/
def subsetCost (s : Finset α) (r : α → ℚ) (n : ℕ) :=
  ∑ t ∈ s.powersetCard n, ∏ i ∈ t, r i

theorem subsetStep (s : Finset α) (r : α → ℚ) {x : α} (hx : x ∉ s) (n : ℕ) :
    subsetCost (insert x s) r (n+1) = subsetCost s r (n+1) + r x * subsetCost s r n := by
  unfold subsetCost
  rw [powersetCard_succ_insert hx, sum_union, sum_image, mul_sum]
  · congr 1
    apply sum_congr rfl
    intro t ht
    exact prod_insert (fun a => hx ((mem_powersetCard.mp ht).1 a))
  · intro t ht u hu e
    have ht' : x ∉ t := fun a => hx ((mem_powersetCard.mp ht).1 a)
    have hu' : x ∉ u := fun a => hx ((mem_powersetCard.mp hu).1 a)
    simpa [erase_insert ht',erase_insert hu'] using congrArg (fun z : Finset α => z.erase x) e
  apply disjoint_left.mpr
  intro t ht hu
  obtain ⟨u,_,rfl⟩ := mem_image.mp hu
  exact hx ((mem_powersetCard.mp ht).1 (mem_insert_self _ _))

theorem powerTangent (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x^(n+1) + (n+1:ℚ)*(y-x)*x^n ≤ y^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have r := mul_le_mul_of_nonneg_left ih hy
    have h : 0 ≤ (n+1:ℚ)*(y-x)^2*x^n := by positivity
    simp only [pow_succ] at r ⊢
    linarith only [r,h]

theorem averageStep (h k : ℕ) (x y z : ℚ) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (he : (h+1:ℚ)*z = h*x+y) :
    (h.choose (k+1):ℚ)*x^(k+1) + y * ((h.choose k:ℚ)*x^k) ≤
    ((h+1).choose (k+1):ℚ)*z^(k+1) := by
  have h1 : ((h+1).choose (k+1):ℚ) = (h.choose k:ℚ) + h.choose (k+1) := by
    exact_mod_cast Nat.choose_succ_succ h k
  have h2 : ((h+1).choose (k+1):ℚ) * (k+1:ℚ) = (h+1:ℚ) * h.choose k := by
    exact_mod_cast (Nat.add_one_mul_choose_eq h k).symm
  have h3 : (h+1:ℚ)*(z-x) = y-x := by linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (powerTangent x z hx hz k) (Nat.cast_nonneg ((h+1).choose (k+1))))
  rw [mul_add,←mul_assoc,←mul_assoc,←mul_assoc,h2]
  rw [mul_comm (h+1:ℚ) (h.choose k:ℚ),mul_assoc (h.choose k:ℚ) _ (z-x),h3,h1,pow_succ]
  ring

@[simp] theorem subsetEmpty (r : α → ℚ) (n : ℕ) : subsetCost ∅ r (n+1) = 0 := by
  unfold subsetCost
  rw [powersetCard_eq_empty.mpr (by simp),sum_empty]

/-- Equalizing rates can only increase every coefficient. This applies to
    eligible slots with both halves identified by their sum. -/
theorem subsetAverage (s : Finset α) (r : α → ℚ) (hr : ∀ i, 0≤r i) (n : ℕ) :
    subsetCost s r n ≤ (s.card.choose n:ℚ) * ((∑ i ∈ s, r i) / s.card)^n := by
  induction s using Finset.induction_on generalizing n with
  | empty => cases n <;> simp [show subsetCost ∅ r 0 = 1 by simp [subsetCost]]
  | @insert a s ha ih =>
    cases n with
    | zero => simp [subsetCost]
    | succ k =>
      rw [subsetStep s r ha,card_insert_of_notMem ha,sum_insert ha]
      push_cast
      refine (add_le_add (ih (k+1)) (mul_le_mul_of_nonneg_left (ih k) (hr a))).trans ?_
      have rs := sum_nonneg (s:=s) (fun i _ => hr i)
      have ra := hr a
      apply averageStep _ _ _ _ _ (by positivity) (by positivity)
      rw [mul_div_cancel₀ _ (by positivity : (s.card:ℚ)+1 ≠ 0)]
      by_cases h : s.card = 0
      · simp [card_eq_zero.mp h]
      rw [mul_div_cancel₀ _ (by exact_mod_cast h : (s.card:ℚ) ≠ 0),add_comm]

theorem subsetFactorial (s : Finset α) (r : α → ℚ) (hr : ∀ i, 0≤r i) (n : ℕ) :
    subsetCost s r n ≤ (∑ i ∈ s, r i)^n / n.factorial := by
  by_cases h : s.card = 0
  · rw [card_eq_zero.mp h]
    cases n <;> simp [show subsetCost ∅ r 0 = 1 by simp [subsetCost]]
  have em : (s.card:ℚ) ≠ 0 := by exact_mod_cast h
  refine (subsetAverage s r hr n).trans ?_
  rw [le_div_iff₀ (by exact_mod_cast n.factorial_pos : 0 < (n.factorial:ℚ))]
  have f : (n.factorial:ℚ) * s.card.choose n ≤ (s.card:ℚ)^n := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose s.card n ▸
      Nat.descFactorial_le_pow s.card n : n.factorial * s.card.choose n ≤ s.card^n)
  calc
    _ = ((n.factorial:ℚ) * s.card.choose n) * ((∑ i ∈ s,r i)/s.card)^n := by ring
    _ ≤ (s.card:ℚ)^n * ((∑ i ∈ s,r i)/s.card)^n := by
      have rs := sum_nonneg (s:=s) (fun i _ => hr i)
      exact mul_le_mul_of_nonneg_right f (by positivity)
    _ = _ := by rw [←mul_pow,mul_div_cancel₀ _ em]

theorem omittedTail (s : Finset α) (r : α → ℚ) (hr : ∀ i, 0≤r i) (n late : ℕ)
    (E p : ℚ) (mass : ∑ i ∈ s, r i ≤ 16*(2*E+late/2048))
    (one : p≤1) (union : p ≤ subsetCost s r n) :
    p ≤ min 1 ((16*(2*E+late/2048))^n / n.factorial) := by
  refine le_min one (union.trans ((subsetFactorial s r hr n).trans ?_))
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (sum_nonneg fun i _ => hr i) mass n
#print axioms subsetAverage
#print axioms omittedTail
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
