import Uniform2754LightWarmCuts
import Uniform2754LightJoinLate

/-! UNTESTED. The public cut pair table `pair64l` of `JoinLate` is the warm pair `warmPair 2 q` for every load `q` from twenty to
twenty-eight, by bounded cases on `q` and kernel decisions for the concrete pairs. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad

theorem warmPair64 (q : ℕ) (h20 : 20 ≤ q) (h28 : q ≤ 28) :
    WarmCore.Intake.Light.Stream.pair64l q = warmPair 2 q := by
  interval_cases q <;> decide +kernel

#print axioms warmPair64
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
