import Alias29PartialWord
import Alias29ContactsPairRanks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paths Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H]
def missing (d : Fin 4) := univ.filter (fun m : Mask => d∈m)
variable (b : Fin 11) (d : Fin 4) (w : Path) (incoming : Bool) (a : H → Path)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
