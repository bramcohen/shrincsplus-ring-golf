import TopBatchFilter2752
namespace Alias29.U2752.TopBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 800000
variable {im : Image} {p : Word} {s t : MachineState} {f d : Nat}
def seek (p : Word) := p - 636#64
private def batchCode := (code.drop 1).take 3
shrincs_block batch := symRun {} batchCode 4096#64 3
variable {no pair next : Word}
end Alias29.U2752.TopBatch
