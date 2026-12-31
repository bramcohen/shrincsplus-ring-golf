import Alias29SrShared
import Alias29Cycles
import Alias29TreeCommon
import Alias29TreeRound
import Alias29TreeCoefRun
import Alias29TreeLeafFrame
import Alias29TreeLeafStep
import Alias29TreeDoubleRun
import Alias29TreeSparsePad
import Alias29SrModel
import Alias29SrWire
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
open FieldTree
open Alias29.Shortage (siteBook)
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 190000
namespace FixedLeaf
variable {h g : Hash} {α β : Type}
def Agree (h g : Hash) : Prop := ∀ q : Query, Alias29.Shortage.LeafCall q → h q = g q
variable (e : Agree h g)
include e
end FixedLeaf
end
end Alias29.Images.Tree
