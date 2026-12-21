import Uniform2754ChainRadiusProofJointShiftLightSixCounterBound
import Uniform2754ChainRadiusProofJointShiftLightSixMono

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Six
open Paired Paired.Duty.RefinedGate.CounterBound

/-- The packed radix depends on the window. Compare decoded coefficients. -/
theorem incomingExtreme (u b q : ℕ) (w : Window) (hu : Width u)
    (hw : tagged q w) (r : ℕ) :
    incomingWord u b q w r ≤ incomingWord u b q (reduce q w) r := by
  simp only [incomingWord, Paired.Duty.RefinedGate.arrivalRead]
  exact arrival_le w u b q hu hw.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.2.1 hw.2.2.2.2.2.2 r

/-- All nonnegative counter words admit the three-window reduction, at every load. -/
theorem monoRun_of_width (u b q : ℕ) (F : CountFee) (hu : Width u) :
    MonoRun u b q F :=
  monoRun_of_incoming u b q F fun w hw _ r => incomingExtreme u b q w hu hw r

#print axioms incomingExtreme
#print axioms monoRun_of_width

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Six
