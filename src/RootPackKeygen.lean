import RootPackSteps
import Keygen2752
import OutputStores2752
namespace Alias29.U2752.RootPack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Startup Alias29.Images.Pk
def haltCode : List (BitVec 32) :=
 [0x02d03023, 0x02e03423, 0x00100293, 0x00000513, 0x00000073]
shrincs_block publish := symRun ⟨true⟩ (haltCode.take 4) 4096#64 5
variable {sub : Submission} {base : Word}
end Alias29.U2752.RootPack
