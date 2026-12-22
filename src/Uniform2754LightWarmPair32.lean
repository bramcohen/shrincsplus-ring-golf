import Uniform2754LightWarmCuts
import Uniform2754LightJoinLate

/-! UNTESTED. The public cut pair table `pair32l` of `JoinLate` is the warm pair `warmPair 1 q` for every load `q` from twenty to
twenty-eight, by bounded cases on `q` and kernel decisions for the concrete pairs. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad

theorem warmPair32 (q : ℕ) (h20 : 20 ≤ q) (h28 : q ≤ 28) :
    WarmCore.Intake.Light.Stream.pair32l q = warmPair 1 q := by
  interval_cases q <;> decide +kernel

#print axioms warmPair32
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
