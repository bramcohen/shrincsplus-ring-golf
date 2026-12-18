import Uniform2754OrdinaryHistoryProbePickRuns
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
def AveragedRowBound (k : Fin 3) (n : ℕ) (d : Fin 4) (C : RowCost (Fin n)) : Prop :=
  ∀ (c : Core k) (m : Paired.Mask)
    (S : Fin n → Finset (Core k)) (M : Fin n → ℚ) (g : Fin n → Status),
    (∀ j,Paired.History (routeOf k) Prod.fst (routeOf k c) (S j) 7 (M j) (g j)) →
    ∀ (r : Fin n → Choice) (V : Fin n → Finset (Core k)) (A : Fin n → ℚ),
    (∀ j,Wide.History2754.Witness.before (r j) d) →
    (∀ j,V j ⊆ S j) → (∀ j,(V j).Nonempty) →
    (∀ j,∀ x ∈ V j,Choice.Matches (routeOf k x) (routeOf k c) 28 (r j)) →
    (∀ j,Paired.History (routeOf k) Prod.fst (routeOf k c) (V j) 8 (A j)
        (afterwards 7 g defer r j)) →
    (∀ j,A j = M j * Paired.cost (g j) (Event.width k) 7 (defer r j) (r j)) →
    (∀ j,V j = Paired.sector (routeOf k) (routeOf k c) 7 (S j) (r j)) →
    ∀ b ∈ Wide.available (Event.width k) 8 (afterwards 7 g defer r),
    ∀ (Z : Fin n → Finset (Core k)) (N : Fin n → ℚ),
    (∀ j,Z j ⊆ V j) → (∀ j,(Z j).Nonempty) →
    (∀ j,∀ x ∈ Z j,Models (routeOf k x) (routeOf k c) 32 (b j)) →
    (∀ j,Paired.History (routeOf k) Prod.fst (routeOf k c) (Z j) 9 (N j)
      (Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j)) →
    (∀ j,N j = A j * Wide.fee (Event.width k) 8 (afterwards 7 g defer r j) (b j)) →
    (∀ j,Z j = Paired.sector (routeOf k) (routeOf k c) 8 (V j) (.plain (b j))) →
    (∑ a ∈ Fintype.piFinset Z,averaged (routeOf k c) d m (routeOf k ∘ a)) ≤
      (∏ j,N j)*C m g r b

theorem averagedCostReplay (k : Fin 3) (n : ℕ) (d : Fin 4) (C : RowCost (Fin n))
    (lo : ∀ m g r b,0 ≤ C m g r b) (prices : AveragedRowBound k n d C) :
    occurrenceCost (deepAt (28+d.val)) k n ≤ Load.unitCap k *
      Wide.History2754.Witness.maskedRaw (Event.width k) d (costRows (Event.width k) C) := by
  let V := costRows (Event.width k) C
  have low : ∀ m g r,0 ≤ V m g r :=
    fun m g r => sum_nonneg fun b _ => mul_nonneg (prod_nonneg fun _ _ => Paired.costPos ..) (lo ..)
  refine (averagedReplay k n d (completeRate k n d V) (completeNN k n d V low) ?_).trans ?_
  · intro c m S M g hp old r T A sub ne model nx paid sectors
    by_cases prior : ∀ i,Wide.History2754.Witness.before (r i) d
    · rw [completeRate,if_pos prior]
      exact Wide.fundedRuns (widthOK k) c.1.isLt (by decide : 8 < 11)
        (fun j x h => hp j x (sub j h)) nx (averaged (routeOf k c) d m) (C m g r)
        (fun _ => averagedNN ..) (fun b _ => lo ..) (prices c m S M g old r T A prior sub ne model nx paid sectors)
    exact averagedUnused k n d V c m g r T A ne nx prior
  unfold Wide.History2754.Witness.maskedRaw
  rw [ignoreUnused]
#print axioms averagedCostReplay
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
