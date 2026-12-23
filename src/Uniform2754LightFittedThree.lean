import Uniform2754LightFirstThree
import Uniform2754LightTerminalThree
import Uniform2754LightFittedLoad
import Uniform2754LightFittedFour

/-! UNTESTED. Load three of the fitted invoice: the first source is zero and the terminal limit is `Lthree`, so the
joined bound depends on the occupancy bases alone.  Same shape as `FittedLoad.four`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FittedLoad

def three (bases : Fin 3 → ℕ → Menu) :=
  savedLoad 2 (fun _ => 0) Lthree bases

theorem three_valid (bases : Fin 3 → ℕ → Menu) : (three bases).Valid 2 :=
  savedLoad_valid 2 (by decide) (fun _ => 0) Lthree
    firstSource_three_zero terminalSource_three_explicit bases

theorem joined_three (bases : Fin 3 → ℕ → Menu) :
    joined 2 ≤ (((three bases).inputs 2).ceiling 2 : ℚ) / 10^9 :=
  TicketInputs.joined_le (t := 2) (by decide) (valid_inputs (three_valid bases))

#print axioms joined_three
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
