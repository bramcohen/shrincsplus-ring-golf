import Uniform2754OrdinaryHistoryProbePickOffer
import Uniform2754OrdinaryReplayBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalRanks Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool (futurePath through36)
variable {H : Type} [Fintype H] [DecidableEq H]

open Wide.History2754.Witness.Discount Ordinary2754.Second Full2754.Positive
theorem averagedUnused (k : Fin 3) (n : ℕ) (d : Fin 4) (V : Wide.History2754.Witness.Strategy (Fin n))
    (c : Core k) (m : Paired.Mask) (g : Fin n → Status) (r : Fin n → Choice)
    (Z : Fin n → Finset (Core k)) (N : Fin n → ℚ) (ne : ∀ j,(Z j).Nonempty)
    (nx : ∀ j,Paired.History (routeOf k) Prod.fst (routeOf k c) (Z j) 8 (N j)
      (afterwards 7 g defer r j)) (bad : ¬∀ i,Wide.History2754.Witness.before (r i) d) :
    (∑ a ∈ Fintype.piFinset Z, averaged (routeOf k c) d m (routeOf k ∘ a)) ≤
      (∏ j,N j) * completeRate k n d V m g r := by
  letI : Nonempty Quad := ⟨quadIso.symm (fun _ => false)⟩
  unfold averaged
  rw [← meanSum]
  unfold mean2
  refine le_trans (avgMono (g:=fun _ => (∏ j,N j) * completeRate k n d V m g r) ?_) (avgConst _).le
  intro y
  refine le_trans (avgMono (g:=fun _ => (∏ j,N j) * completeRate k n d V m g r) ?_) (avgConst _).le
  intro z
  dsimp only
  rw [← redrawPath k c y z]
  rw [completeRate,if_neg bad]
  have one : 1 ≤ ∏ j,N j := by
    apply Finset.one_le_prod
    intro j _
    have pos : 1 ≤ (Z j).card := card_pos.mpr (ne j)
    exact (show (1:ℚ) ≤ (Z j).card by exact_mod_cast pos).trans
      (Paired.totalHistory (widthOK k) c.1.isLt (nx j))
  refine le_trans ?_ (le_mul_of_one_le_left
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Wide.History2754.Witness.verifiedNN ..) one)
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => Wide.History2754.Witness.verifiedNN ..) (mem_univ (redraw k 10 (redraw k 9 c (quadIso y)) (quadIso z))))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Wide.History2754.Witness.verifiedNN ..)

#print axioms averagedUnused
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
