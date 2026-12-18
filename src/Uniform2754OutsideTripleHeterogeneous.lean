import Uniform2754OutsideTripleRepairPivot
import Uniform2754OutsideTripleRepairDrop
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

/-- Individual helper prices may vary with the probe and token. -/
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

def localHalf {lo hi : ℕ} (nn : ∀ a, 0 ≤ W a)
    (rate : ∀ e ∈ tokens, ∀ b, lo ≤ b → b < hi → Hits b e → affordable k t r W e) :
    Band k t r W lo hi where
  C L := mass W (realizes k t r L)
  base _ := le_rfl
  row ok e he b l h hit := poolRow nn ok (rate e he b l h hit)

def localDrop {d : ℕ} (nn : ∀ a, 0 ≤ W a)
    (rate : ∀ e ∈ tokens, ∀ b, b ≠ d → b < 24 → Hits b e → affordable k t r W e) :
    Drop k t r W d where
  C L := mass W (realizes k t r L)
  base _ := le_rfl
  row ok e he b l h hit := poolRow nn ok (rate e he b l h hit)

#print axioms localDrop
#print axioms localHalf
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
