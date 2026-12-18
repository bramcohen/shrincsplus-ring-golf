import Uniform2754HighSourceSlots

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset
open scoped Classical
noncomputable section
variable {α Ω : Type} [DecidableEq α]
set_option maxHeartbeats 2500000

def orderedCost (s : Finset α) (r : α → ℚ) (j : ℕ) := (j.factorial:ℚ)*subsetCost s r j

theorem markerUpdate (s : Finset α) (r : α → ℚ) {a : α} (ha : a ∉ s) (j : ℕ) :
    orderedCost (insert a s) r (j+1) =
      orderedCost s r (j+1) + (j+1:ℚ)*r a*orderedCost s r j := by
  unfold orderedCost
  rw [subsetStep s r ha,Nat.factorial_succ]
  push_cast
  ring

theorem dormantBound (s : Finset α) (r : α → ℚ) (hr : ∀ i, 0≤r i) (j : ℕ) :
    orderedCost s r j ≤ (s.card.descFactorial j:ℚ)*((∑ i ∈ s,r i)/s.card)^j := by
  rw [orderedCost,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (subsetAverage s r hr j) (by positivity)

def eventMass [Fintype Ω] (w : Ω → ℚ) (A : Ω → Prop) := ∑ x, if A x then w x else 0

/-- This transfer needs only an upper bound for each prescribed subset.
    The same outcome may activate many subsets. -/
theorem activationTail [Fintype Ω] (w : Ω → ℚ) (hw : ∀ x, 0≤w x)
    (unit : ∑ x, w x = 1) (s : Finset α) (live : Ω → Finset α)
    (incl : ∀ x, live x ⊆ s) (r : α → ℚ) (hr : ∀ i, 0≤r i) (n late : ℕ)
    (E : ℚ) (mass : ∑ i ∈ s, r i ≤ 16*(2*E+late/2048))
    (hit : ∀ t ∈ s.powersetCard n, eventMass w (fun x => t ⊆ live x) ≤ ∏ i ∈ t, r i) :
    eventMass w (fun x => n≤(live x).card) ≤
      min 1 ((16*(2*E+late/2048))^n / n.factorial) := by
  apply omittedTail s r hr n late E _ mass
  · rw [←unit,eventMass]
    apply sum_le_sum
    intro x _
    split
    · exact le_rfl
    exact hw x
  refine le_trans ?_ (sum_le_sum hit)
  unfold eventMass
  rw [sum_comm (s:=s.powersetCard n)]
  apply sum_le_sum
  intro x _
  have nn (t : Finset α) (_ : t ∈ s.powersetCard n) :
      0 ≤ @ite ℚ (t ⊆ live x) (Classical.propDecidable _) (w x) 0 := by split <;> [exact hw x;exact le_rfl]
  split
  · rename_i h
    obtain ⟨t,ht,card⟩ := exists_subset_card_eq h
    have hm := mem_powersetCard.mpr (And.intro (Subset.trans ht (incl x)) card)
    simpa only [if_pos ht] using (single_le_sum nn hm)
  exact sum_nonneg nn

/-- A shared omission debit remains outside a choice of continuations. -/
theorem sharedPruning {a b omitted paid actual : ℚ}
    (skip : omitted ≤ paid) (left : actual ≤ a+omitted) (right : actual ≤ b+omitted) :
    actual ≤ min a b + paid := by
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    exact left.trans (add_le_add_right skip a)
  rw [min_eq_right h]
  exact right.trans (add_le_add_right skip b)

theorem numericalPadding :
    (10001/10000:ℚ)*(1+1/2^14)*(1+1/2^20) ≤ 1025/1024 ∧
    (10001/10000:ℚ)*(1+1/2^14)*(1+1/2^26)*(1+1/2^24) ≤ 1025/1024 := by norm_num
#print axioms activationTail
#print axioms dormantBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
