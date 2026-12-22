import Uniform2754LightTraceOne
import Uniform2754LightWildShare

/-! UNTESTED. `traceAmount` at stage one with both parts explicit: the sparse ordinary sum `stageOneSparse` plus
`sumTo (fun k => wild k * feeSum 3 (stageOneFee ..) k) 4`, the wild count times a fee sum that does not depend on it.
`stageOneFee` is the fee of `middleAmount` at `b = 1`. No `sorry`. -/
namespace Uniform2754.LightInteriorFixed
open Uniform2754.LightCost Uniform2754.LightSixAmount

def stageOneFee (u : Nat) (base tag : Nat → Nat → Nat → Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  fun k x y z a c t => foldedStage u 1 false false k x y z c t (stepPrice 3 (storedMenu base tag (6-1)) k x y z a c t)

theorem middleAmount_wild_one (u : Nat) (wild : Nat → Nat) (base tag : Nat → Nat → Nat → Nat) :
    middleAmount u 1 (fun _ _ _ _ _ _ _ => 0) wild base tag =
      sumTo (fun k => wild k * feeSum 3 (stageOneFee u base tag) k) 4 := by
  unfold middleAmount
  exact sixAmount_wild 3 wild _

end Uniform2754.LightInteriorFixed

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad


open FittedLoad (Arrivals)
open _root_.Uniform2754.LightNumericBill (TraceRows)
open _root_.Uniform2754.LightInteriorFixed (stageOneSparse stageOneFee middleAmount_wild_one)
open _root_.Uniform2754.LightSixAmount (feeSum)

theorem traceAmount_one_wild (base tags : Fin 3 → ℕ → Menu)
    (r : ∀ i, TraceRows (traceSetup 2 (FittedLoad.three FittedLoad.sixBase).cuts i)) (i : Fin 3) :
    traceAmount base tags r 1 i =
      stageOneSparse (Event.width i) (fun k x y z a c t => (r i).ordinary k 1 x y z a c t)
        (fun m => base i m) (fun m => tags i m) +
      _root_.Uniform2754.LightCost.sumTo (fun k => (r i).wild k 1 *
        feeSum 3 (stageOneFee (Event.width i) (fun m => base i m) (fun m => tags i m)) k) 4 := by
  rw [traceAmount_one, middleAmount_wild_one]

#print axioms traceAmount_one_wild
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
