import Uniform2752LightWarmTests64
import Uniform2754LightTestLayers

/-! UNTESTED. The compact width 64 setup of the late loads. -/
set_option autoImplicit false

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

/-- UNTESTED. The compact width 64 setup at load `q`: the public cut pair `pair64l q` and the cubes `first64` and `middle16`, independent of `grid`. -/
def compactLate64 (q : ℕ) : WarmCore.Intake.Light.Setup :=
  ⟨64, q, (WarmCore.Intake.Light.Stream.pair64l q).1, (WarmCore.Intake.Light.Stream.pair64l q).2,
    WarmCore.Intake.Light.Stream.first64, WarmCore.Intake.Light.Stream.middle16⟩

/-- UNTESTED. Every test of the width 64 trace setup at a late load is the test of `compactLate64`: `warmCuts_late` and `warmPair64` give the
cut pair, `test_layers` with `matchFirst64` and `matchMiddle16` the cubes. -/
theorem warmTest_eq_compact64 (t : Fin 28) (h : 19 ≤ t.val) (j : ℕ) :
    (traceSetup t (warmCuts t) 2).test j = (compactLate64 (t.val + 1)).test j := by
  have hq1 : 20 ≤ t.val + 1 := by omega
  have hq2 : t.val + 1 ≤ 28 := by have := t.isLt; omega
  have e : warmCuts t 2 t = WarmCore.Intake.Light.Stream.pair64l (t.val + 1) := by
    rw [warmCuts_late t h 2, warmPair64 _ hq1 hq2]
  show (⟨64, t.val + 1, (warmCuts t 2 t).1, (warmCuts t 2 t).2, grid.c, grid.m⟩ : WarmCore.Intake.Light.Setup).test j =
    (compactLate64 (t.val + 1)).test j
  rw [e]
  exact WarmCore.Intake.Light.Stream.test_layers
    (fun l hl => (WarmCore.Intake.Light.Stream.matchFirst64 l hl).symm)
    (fun l hl => (WarmCore.Intake.Light.Stream.matchMiddle16 l hl).symm) j

#print axioms warmTest_eq_compact64
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
