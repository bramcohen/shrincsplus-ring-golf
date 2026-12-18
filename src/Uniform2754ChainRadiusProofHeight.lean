import Uniform2754ChainRadiusProofTiny
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

abbrev J (i : Fin 4) := ceilingDepth i
abbrev C (i : Fin 4) := History2754.catalogue i (J i)
def levelsAt (i : Fin 4) : Finset ℕ :=
  if i.val < 2 then {0,2,6,14,30,62,126,254,510} else {0,4,12,28,60,124,252,508}

theorem menuHeights (i : Fin 4) : heights (J i) (C i) = levelsAt i := by
  fin_cases i <;> decide +kernel

theorem extra (j : ℕ) : (Pilot.actual j).ctx.extra = 0 := by rfl

#print axioms menuHeights

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
