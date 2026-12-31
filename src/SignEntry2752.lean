import Images2752
import InputLayout2752
import SignStartInvariant
import SignGateHash
import PaidSignPaths
namespace Alias29.U2752.Signer.Entry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PaidSign (Piece)
set_option autoImplicit false
set_option maxRecDepth 5500
def callCode : List (BitVec 32) := [0x00002137, 0x8d010113, 0x00000593, 0x7fc040ef]
shrincs_block setup := symRun {} callCode 0x1000 4
variable {s t : MachineState} {sk : SecretKey} {m : Message}
variable {h : Hash} {top post : MachineState → Prop} {treeBlocks restBlocks budget : Nat}
end Alias29.U2752.Signer.Entry
