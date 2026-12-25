import Uniform2752LightWarmTests16
import Uniform2754LightFourthChecks20

/-! UNTESTED. Test three of the load twenty width sixteen trace setup. -/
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


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward.RoundedRates.Direct.Inverse.LeanBridge (binding)
open FittedLoad (Arrivals)
open _root_.Uniform2754.LightNumericBill (JointStrip TraceRows Strips)

/-- UNTESTED. Test three of the concrete width sixteen setup at load twenty (`t = 19`), the first concrete late test beyond the joined
range: `fourthChecks20` with the cubes `grid.a` and `grid.m`, and the cut pair `warmPair 0 20 = firstPair20` (`warmCuts_late`, `warmPair16`). -/
theorem warmFour20 : (traceSetup 19 (warmCuts 19) 0).test 3 = true := by
  have e : warmCuts 19 0 19 = WarmCore.Intake.Light.Stream.firstPair20 := by
    rw [warmCuts_late 19 (by decide) 0]
    show warmPair 0 20 = WarmCore.Intake.Light.Stream.firstPair20
    rw [← warmPair16 20 (by omega) (by omega)]
    rfl
  show (⟨16, 20, (warmCuts 19 0 19).1, (warmCuts 19 0 19).2, grid.a, grid.m⟩ : WarmCore.Intake.Light.Setup).test 3 = true
  rw [e]
  exact WarmCore.Intake.Light.Stream.fourthChecks20 (fun l hl => WarmCore.Intake.Light.Stream.matchFirst16 l hl)
    (fun l hl => WarmCore.Intake.Light.Stream.matchMiddle16 l hl) 3 (by omega)

#print axioms warmFour20
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
