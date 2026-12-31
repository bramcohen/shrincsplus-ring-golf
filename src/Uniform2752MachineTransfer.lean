import Uniform2752TopScan
import HonestCostTransfer
import Keygen2752
import Uniform2754FinalLayouts21
import Uniform2754FinalRedraw21
namespace Uniform2752.Machine
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.U2754.Images Alias29.U2752.Keygen
open ShrincsGolfCandidate.CodeW (umean)
open Short2755.Windows (biasFactor)
open Short2755.Primary.RootGame.Counter92 (redraw)
open scoped ENNReal Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option autoImplicit false
variable (seed : BitVec 128) (D : Finset Query) (cover : ∀ a, request seed a ∈ D)
theorem layouts_nonempty : ((univ : Finset RawTable).image unpackCoefficients).Nonempty := by
 have h : layouts.Nonempty := card_pos.mp (by rw [layouts_card]; exact fieldCount_pos)
 exact h
def installedDraw {Ω : Type} (next : RawTable → ProbComp Ω) : ProbComp Ω :=
 redraw unpackCoefficients layouts_nonempty next
end
end Uniform2752.Machine
