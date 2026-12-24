import Uniform2754LightWarmRootRange
import Uniform2754LightScanAll

/-! UNTESTED. Tests of the warm cut setups from one chain scan. For loads 20 to 27 `warmRoot_range` gives the stage zero
root test, so `scanChain` of the setup `traceSetup t (warmCuts t) i` passing for `m` stages gives `test n` for every `n <= m`
(`warm_tests`). No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
namespace BankLoad

open WarmCore.Intake.Light.Stream (scanChain scanChain_all)

theorem warm_tests (t : Fin 28) (h20 : 20 ≤ t.val) (i : Fin 3) (m : Nat)
    (h : scanChain (traceSetup t (warmCuts t) i) m = true) (n : Nat) (hn : n ≤ m) :
    (traceSetup t (warmCuts t) i).test n = true :=
  scanChain_all _ m (warmRoot_range t h20 i) h n hn

#print axioms warm_tests
end BankLoad
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
