import Uniform2754OrdinaryHistoryProbePickBandsDirectRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

theorem transferPos (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (r : H → Run) :
    0 ≤ transition g u b m r := by
  rw [transition,←sends,←rankOnce]
  exact mul_nonneg (prod_nonneg (fun _ _ => Paired.costPos ..))
    (div_nonneg (sum_nonneg fun _ _ => nonnegAvg _) (by positivity))

theorem pricedMono (g : H → Status) (u k : ℕ) (b : Fin 11) (m : Mask)
    (Y Z : (H → Choice) → ℚ)
    (p : ∀ r ∈ Wide.available u b.val g,activations g r < k →
      Y (Choice.plain ∘ r) ≤ Z (Choice.plain ∘ r)) :
    priced g u k b m Y ≤ priced g u k b m Z := by
  refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_ (transferPos ..)
  split
  · exact p r hr ‹_›
  exact le_rfl

theorem pricedNN (g : H → Status) (u k : ℕ) (b : Fin 11) (m : Mask)
    (Y : (H → Choice) → ℚ)
    (p : ∀ r ∈ Wide.available u b.val g,activations g r < k → 0 ≤ Y (Choice.plain ∘ r)) :
    0 ≤ priced g u k b m Y := by
  refine sum_nonneg fun r hr => mul_nonneg (transferPos ..) ?_
  split
  · exact p r hr ‹_›
  exact le_rfl

theorem noClip {C : RowCost H} (nn : ∀ m g r b,0 ≤ C m g r b)
    (u k : ℕ) (d : Fin 4) (j : Band) (a : ℕ) (g : H → Status) :
    directRun u k d C j 0 a g =
      ∑ m ∈ first d,priced g u k 7 m (last u k C false ∅ a j m g) := by
  rw [directRun]
  refine max_eq_right (sum_nonneg fun m _ => pricedNN _ _ _ _ _ _ fun r _ _ => ?_)
  unfold last plainKeep
  refine sum_nonneg fun z _ => mul_nonneg (prod_nonneg fun _ _ => Paired.costPos ..) ?_
  simp only [limitedRow]
  split_ifs <;> first | exact le_rfl | exact le_min (nn ..) (by norm_num)

#print axioms pricedMono
#print axioms noClip
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
