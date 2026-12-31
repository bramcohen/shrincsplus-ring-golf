import TopBatchCode2752
namespace Alias29.U2752.TopBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 800000
variable {im : Image} {p : Word} {s t : MachineState} {i d n a v : Nat}
abbrev Items := List (Nat × Nat)
end Alias29.U2752.TopBatch
