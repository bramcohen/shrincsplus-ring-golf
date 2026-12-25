import Uniform2752LightTraceStrip
import Uniform2754LightWarmCuts
import Uniform2754LightWarmPair32
import Uniform2754LightMatchFirst32
import Uniform2754LightMatchMiddle16
import Uniform2754LightJoinLate

/-! UNTESTED. Tests zero to two of the concrete width 32 trace setup `traceSetup t (warmCuts t) 1` for every load `t.val + 1` from
twenty to twenty-eight: `triple32late` at the cubes `Cube32B1.data` and `Cube16B7.data` (`matchFirst32`, `matchMiddle16`), with the cut
pair `warmPair 1 (t.val+1)` (`warmCuts_late`, `warmPair32`). -/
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

theorem warmTests32 (t : Fin 28) (h : 19 ≤ t.val) (n : ℕ) (hn : n ≤ 2) :
    (traceSetup t (warmCuts t) 1).test n = true := by
  have hq1 : 20 ≤ t.val + 1 := by omega
  have hq2 : t.val + 1 ≤ 28 := by have := t.isLt; omega
  have e : warmCuts t 1 t = WarmCore.Intake.Light.Stream.pair32l (t.val + 1) := by
    rw [warmCuts_late t h 1, warmPair32 _ hq1 hq2]
  show (⟨32, t.val + 1, (warmCuts t 1 t).1, (warmCuts t 1 t).2, grid.b, grid.m⟩ : WarmCore.Intake.Light.Setup).test n = true
  rw [e]
  exact WarmCore.Intake.Light.Stream.triple32late (t.val + 1) hq1 hq2
    WarmCore.Intake.Light.Stream.matchFirst32 WarmCore.Intake.Light.Stream.matchMiddle16 n hn

#print axioms warmTests32
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
