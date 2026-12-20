import Uniform2754HighSourceOrderedEventOrdIncreasingPreserve
import Uniform2754HighSourceOrderedEventOrdBellmanCompare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (a : ℕ) (pat : Pat) (endPay : Res → Bool → ℚ)
  (H K : Ticket → Prop)

/-- A sufficient terminal condition for a four-day block without a
forbidden resolution. -/
theorem increasing_block (he : Increasing endPay)
    (hr : ranksOnly H) (hw : matchesPat x a H pat) (hk : logEvent k x H K a)
    (ht : a+4 ≤ 46) (c : Bool) (hc : ∀ y, K y → decide (onS k x y a) = c) :
    weight K (fun y => endPay (board k x a 4 y) (decide (onS k x y (a+4)))) ≤
      probability K * backward k a pat endPay 4 (fun _ => false) c :=
  compare_block k x a pat endPay H K (increasing_checks k a pat endPay he) hr hw hk ht c hc

/-- The terminal function for one helper, with the other helpers fixed.
A day already paid by another helper contributes no new discount. -/
def jointPay (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (n : ℕ)
    (m : Res) (c : Bool) : ℚ :=
  (∏ i, if paid i || m i then (1 : ℚ) else fee i) * tail (min 16 (n + c.toNat))

theorem joint_increasing (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (n : ℕ)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) : Increasing (jointPay paid fee tail n) := by
  constructor
  · intro m m' h c
    apply mul_le_mul_of_nonneg_right _ (hn _ (min_le_left _ _))
    apply prod_le_prod
    · intro i _
      split
      · norm_num
      exact (hf i).1
    intro i _
    by_cases hp : paid i = true
    · simp [hp]
    cases e : m i
    · cases m' i <;> simp [hp,(hf i).2]
    simp [hp,h i e]
  intro m
  apply mul_le_mul_of_nonneg_left
  · by_cases h : n < 16
    · simpa [min_eq_right h.le,min_eq_right (show n+1 ≤ 16 from h)] using hm n h
    have he : 16 ≤ n := by omega
    simp [min_eq_left he,min_eq_left (show 16 ≤ n+1 by omega)]
  apply prod_nonneg
  intro i _
  split
  · norm_num
  exact (hf i).1

#print axioms increasing_block
#print axioms joint_increasing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
