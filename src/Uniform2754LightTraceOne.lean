import Uniform2754LightTraceAmounts
import Uniform2754LightStageOneAmount

/-! UNTESTED. `traceAmount` at stage one. `stageOneSparse` is the sparse ordinary sum of `middleAmount_one`; `traceAmount_one`
shows `traceAmount base tags r 1 i` is that sum for the saved ordinary rows plus the amount with no ordinary count and the same
wild multiplicity, so the stage-one stored numerator only evaluates the three sums over `k`, `x`, `a`. No `sorry`. -/
namespace Uniform2754.LightInteriorFixed
open Uniform2754.LightCost Uniform2754.LightSixAmount

def stageOneSparse (u : Nat) (ord : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (base tag : Nat → Nat → Nat → Nat) : Nat :=
  sumTo (fun k => sumTo (fun x => sumTo (fun a => ord k x 0 0 a 0 0 *
      foldedStage u 1 false false k x 0 0 0 0 (stepPrice 3 (storedMenu base tag (6-1)) k x 0 0 a 0 0))
    (if x == 0 then 1 else 2)) (4-k)) 4

theorem middleAmount_one_sparse (u : Nat) (ord : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (wild : Nat → Nat)
    (base tag : Nat → Nat → Nat → Nat)
    (ho : ∀ k x y z a c t, (y ≠ 0 ∨ z ≠ 0 ∨ c ≠ 0 ∨ t ≠ 0) → ord k x y z a c t = 0) :
    middleAmount u 1 ord wild base tag =
      stageOneSparse u ord base tag + middleAmount u 1 (fun _ _ _ _ _ _ _ => 0) wild base tag :=
  middleAmount_one u ord wild base tag ho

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
open _root_.Uniform2754.LightInteriorFixed (middleAmount stageOneSparse middleAmount_one_sparse traceRows_one_sparse)

theorem traceAmount_one (base tags : Fin 3 → ℕ → Menu)
    (r : ∀ i, TraceRows (traceSetup 2 (FittedLoad.three FittedLoad.sixBase).cuts i)) (i : Fin 3) :
    traceAmount base tags r 1 i =
      stageOneSparse (Event.width i) (fun k x y z a c t => (r i).ordinary k 1 x y z a c t)
        (fun m => base i m) (fun m => tags i m) +
      middleAmount (Event.width i) 1 (fun _ _ _ _ _ _ _ => 0) (fun k => (r i).wild k 1)
        (fun m => base i m) (fun m => tags i m) := by
  unfold traceAmount
  rw [if_neg (by decide)]
  exact middleAmount_one_sparse _ _ _ _ _ (traceRows_one_sparse (r i))

#print axioms traceAmount_one
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
