import Uniform2754LightTerminalFive
import Uniform2754LightFittedFour

/-! UNTESTED. The saved prefix proof and both source bounds leave
only the choice of occupancy bases in the load-five ceiling. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000

namespace FittedLoad

def five (bases : Fin 3 → ℕ → Menu) :=
  savedLoad 4 (fun w => firstFiveLimit w.k) (fun h w => terminalFiveLimit h w.k) bases

theorem five_valid (bases : Fin 3 → ℕ → Menu) : (five bases).Valid 4 :=
  savedLoad_valid 4 (by decide) (fun w => firstFiveLimit w.k)
    (fun h w => terminalFiveLimit h w.k) firstSource_five terminalSource_five bases

theorem joined_five (bases : Fin 3 → ℕ → Menu) :
    joined 4 ≤ (((five bases).inputs 4).ceiling 4 : ℚ) / 10^9 :=
  TicketInputs.joined_le (t := 4) (by decide) (valid_inputs (five_valid bases))

#print axioms joined_five
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
