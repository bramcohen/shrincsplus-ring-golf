import Uniform2752LocalFourCost
import Uniform2754OrdinaryHistoryProbePickFundedBoard
import Uniform2754OrdinaryHistoryProbePickNetLedger

/-! Statement and proofs; built by the lead before landing.

LocalFour section 1, closing step: the row bound for `localFour`. The first bound is already
proved on every row (`fromBoards` over `netChecks` of `netComputedLedger`). Given the second bound
`AveragedRowBound k n d (netComputed1 choose k n d)`, the minimum of two row bounds is a row bound
(the product of the final masses is nonnegative, so multiplication by it distributes over the
minimum), and the cost `limitedRow (localFour choose k n d)` is the minimum of
`limitedRow (netComputed choose k n d)` and `netComputed1 choose k n d`. -/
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

open Pool (BatchData)
open Paired.History2754Arrival

theorem averaged_min {k : Fin 3} {n : ℕ} {d : Fin 4} {C E : RowCost (Fin n)}
    (first : AveragedRowBound k n d C) (second : AveragedRowBound k n d E) :
    AveragedRowBound k n d (fun m g r b => min (C m g r b) (E m g r b)) := by
  intro c m S M g old r V A prior sv nv mv mid paid sectors b avail Z N sz nz mz nx bill last
  have hu := widthOK k
  have hw : ((routeOf k c).site 0).val < Event.width k := c.1.isLt
  have nn : 0 ≤ ∏ j,N j := prod_nonneg fun j _ =>
    (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (nx j))
  beta_reduce
  rw [mul_min_of_nonneg _ _ nn]
  exact le_min (first c m S M g old r V A prior sv nv mv mid paid sectors b avail Z N sz nz mz nx
    bill last) (second c m S M g old r V A prior sv nv mv mid paid sectors b avail Z N sz nz mz nx
    bill last)

theorem averaged_netComputed (choose : Guide) (k : Fin 3) (n : ℕ) (l : 3 ≤ n) (h : n ≤ 28)
    (d : Fin 4) : AveragedRowBound k n d (limitedRow (netComputed choose k n d)) :=
  fromBoards k n d _ l h (netChecks k n d _ (netComputedLedger choose k n l h d).2)

theorem limitedRow_localFour (choose : Guide) (k : Fin 3) (n : ℕ) (d : Fin 4) :
    limitedRow (localFour choose k n d) =
      fun m g r b => min (limitedRow (netComputed choose k n d) m g r b)
        (netComputed1 choose k n d m g r b) := by
  funext m g r b
  simp only [limitedRow, localFour]
  exact min_right_comm _ _ _

theorem averaged_localFour (choose : Guide) (k : Fin 3) (n : ℕ) (l : 3 ≤ n) (h : n ≤ 28)
    (d : Fin 4) (second : AveragedRowBound k n d (netComputed1 choose k n d)) :
    AveragedRowBound k n d (limitedRow (localFour choose k n d)) := by
  rw [limitedRow_localFour]
  exact averaged_min (averaged_netComputed choose k n l h d) second

#print axioms averaged_min
#print axioms averaged_netComputed
#print axioms averaged_localFour
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
