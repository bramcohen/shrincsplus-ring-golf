import Uniform2754LightPackedSource
import Uniform2754LightFittedFour

/-! UNTESTED. The first and terminal limits may vary by window.
Both are certified by the packed row checks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000

namespace FittedLoad

def five (L : Window → ℕ) (Z : Bool → Window → ℕ) (bases : Fin 3 → ℕ → Menu) :=
  savedLoad 4 L Z bases

theorem five_valid {L : Window → ℕ} {Z : Bool → Window → ℕ}
    (first : PackedFirst 5 L) (last : PackedTerminal 5 Z) (bases : Fin 3 → ℕ → Menu) :
    (five L Z bases).Valid 4 :=
  savedLoad_valid 4 (by decide) L Z first.source last.source bases

theorem joined_five {L : Window → ℕ} {Z : Bool → Window → ℕ}
    (first : PackedFirst 5 L) (last : PackedTerminal 5 Z) (bases : Fin 3 → ℕ → Menu) :
    joined 4 ≤ (((five L Z bases).inputs 4).ceiling 4 : ℚ) / 10^9 :=
  TicketInputs.joined_le (t := 4) (by decide) (valid_inputs (five_valid first last bases))

#print axioms joined_five
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
