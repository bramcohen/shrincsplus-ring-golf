import TopBatchDispatch2752
import KeygenImageChecks
import SignImage2752
import WordMem
namespace Alias29.U2752.TopBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopCombine
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
variable {im : Image} {b : Word} {s t u : MachineState}
variable {f a r d m n i j k : Nat} {xs : Items}
def singleton (s : MachineState) (a k : Nat) : Items :=
 [(a+32*k, TopBatch.read s (a+32*k+28))]
end Alias29.U2752.TopBatch
