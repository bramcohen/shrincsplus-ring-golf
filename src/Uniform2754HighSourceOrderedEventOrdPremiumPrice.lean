import Uniform2754HighSourceOrderedEventOrdPremiumMask

/-! A rational test using only the two-cell term of the Catalan
allowance. A nonempty mask omits at most three days. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {D : Type} [Fintype D] [DecidableEq D]

def twoCell (w : D → ℚ) (S : Finset D) : ℚ :=
  (∏ d ∈ S, (4 * w d)^2) * (1/2)

theorem premium_floor (hD : Fintype.card D ≤ 4) (w p : D → ℚ)
    (hp : ∀ d, (4 * w d)^2 ≤ p d) (hu : ∀ d, p d ≤ 1/8)
    (S : Finset D) :
    twoCell w S ≤ maskMass p S := by
  have hcard : (univ \ S).card ≤ 4 := (card_le_univ _).trans hD
  have hs : (1/2 : ℚ) ≤ ∏ d ∈ univ \ S, (1 - p d) := by
    calc
      _ ≤ (7/8 : ℚ)^4 := by norm_num
      _ ≤ (7/8 : ℚ)^(univ \ S).card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
      _ = ∏ _d ∈ univ \ S, (7/8 : ℚ) := by rw [prod_const]
      _ ≤ _ := prod_le_prod (fun _ _ => by norm_num) (fun d _ => by linarith [hu d])
  exact mul_le_mul (prod_le_prod (fun _ _ => sq_nonneg _) (fun d _ => hp d)) hs
    (by norm_num) (prod_nonneg fun d _ => (sq_nonneg _).trans (hp d))

#print axioms premium_floor
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
