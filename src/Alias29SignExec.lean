import Alias29DpTab
import Alias29StartStrip
import Alias29StartBlocks
namespace Alias29.Images.Startup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
noncomputable section
set_option maxRecDepth 3500
set_option maxHeartbeats 120000
def topFuel := 130*491159+104547528
structure Plan (A : Type) where
 root : OracleComp HashSpec (Option A)
 left : A → Node
 right : A → Node
 step : A → BitVec 256 → Loop.Body
variable {A : Type} (d : Plan A)
variable {s : MachineState} {top : A → MachineState → Prop} {P : A → BitVec 256 → Loop.Guard}
end
end Alias29.Images.Startup
