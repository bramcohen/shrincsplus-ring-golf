import Uniform2754OutsideTripleRepairPivot
import Uniform2754OutsideTripleRepairBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}
def affordable (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (e : Token) :=
 ∃ p : Fin n → ℚ, (∀ i,0 ≤ p i) ∧ (∑ i,p i) ≤ 30/2048 ∧
   ∀ i, Local k t r W i e (p i)
theorem poolRow {S : Finset (Fin n)} {L : History n} {e : Token}
  (nn : ∀ a, 0 ≤ W a) (ok : Available S L) (price : affordable k t r W e) :
  (∑ i ∈ S, mass W (realizes k t r ((e,i)::L))) ≤
   30/2048 * mass W (realizes k t r L) := by
 obtain ⟨p,pos,cost,rate⟩ := price
 refine le_trans (sum_le_sum fun i hi => localized ok hi (rate i)) ?_
 rw [←sum_mul]
 exact mul_le_mul_of_nonneg_right
  ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => pos i)).trans cost)
  (sum_nonneg fun a _ => ite_nonneg (nn a) le_rfl)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
