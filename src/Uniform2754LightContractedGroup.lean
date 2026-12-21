import Uniform2754ChainRadiusProofJointShiftLightContract
import Uniform2754LightFiberSum
/-!
UNTESTED (not built by the author).

`contracted` grouped by the number `r` of due items: the inner sum over the selected masks `m` of
`weight * cached ... (due inc d m).card` equals the sum over `r < 5` of the sums over the masks with
`(due inc d m).card = r`.  This is the grouping by `r` that the rowwise bound of the b7 source starts from.
No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint

set_option exponentiation.threshold 1500000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000

open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)

open PhysicalSum.ChainRim
namespace WideFinal

theorem contracted_by_card (C R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) :
    contracted C R i n d inc fst w E L =
      ∑ s ∈ range (populationSize w.k (fun t : Bool => if t then L else E) + 1),
        ∑ r ∈ range 5,
          ∑ m ∈ Paired.Duty.selected d inc fst with (Partial.due inc d m).card = r,
            weight C (Event.width i) w.k (fun t : Bool => if t then L else E) n
              (n - (advance w E L).k) (E+L) s (Partial.due inc d m) m *
              cached R n d (advance w E L) s m r := by
  unfold contracted
  refine sum_congr rfl fun s _ => ?_
  exact LightFiberSum.sum_by_key (Paired.Duty.selected d inc fst) (fun m => (Partial.due inc d m).card) 5
    (fun m _ => Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (Partial.due inc d m)))
    (fun m r => weight C (Event.width i) w.k (fun t : Bool => if t then L else E) n
      (n - (advance w E L).k) (E+L) s (Partial.due inc d m) m * cached R n d (advance w E L) s m r)

#print axioms contracted_by_card
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
