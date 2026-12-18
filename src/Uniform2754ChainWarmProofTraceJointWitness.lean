import Uniform2754ChainWarmProofTraceSleepFold
import Uniform2754ChainWarmProofTraceCombined
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 340000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse

open WarmCore.Intake (Occupancy)
open WarmCore.Intake
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 65536

open Bulk.Capped (grid validated)
open Light.Stream (Saved)
open LeanBridge (binding)


namespace Frames
open Send
variable {i : Fin 28}
def reduced (T : Frames i) (d : Fin 4) :=
  ∑ s ∈ live T, keptMass T s * Send.collect (i.val+1) 26 d (Send.midPrice grid.m) s
    (fun e => Send.Sleep.reduced e (i.val+1) d (Send.endPrice WarmCore.Cube16B8.data))

theorem reduce (T : Frames i) (d : Fin 4) : jointCost T d = reduced T d := by
  unfold jointCost reduced
  have h : (fun e : Send.Ticket => e.contract (i.val+1) d (Send.endPrice WarmCore.Cube16B8.data)) =
      (fun e => Send.Sleep.reduced e (i.val+1) d (Send.endPrice WarmCore.Cube16B8.data)) :=
    funext fun e => Send.Sleep.reducedEq e _ _ _
  rw [h]

theorem jointWitness (T : Frames i) (hi : 3 ≤ i.val+1)
    (fees : Fin 4 → ℚ) (allowance x : ℚ)
    (hf : ∀ d,reduced T d ≤ fees d)
    (hw : withheld T ≤ allowance)
    (hx : (∑ d,fees d) + allowance ≤ x) :
    Tight.Witness (2^500) i x := by
  apply assembled T hi
  refine le_trans (add_le_add ?_ hw) hx
  exact sum_le_sum (fun d _ => (reduce T d).le.trans (hf d))

#print axioms jointWitness
