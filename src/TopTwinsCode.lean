import Images2752
import WordMem
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000
def code : List (BitVec 32) := (Keygen.Image2752.treeWords.drop 283).take 17
shrincs_block test := symRun {} (code.take 1) 4096 1
shrincs_block low := symRun {} ((code.drop 1).take 2) 4096 2
shrincs_block high := symRun {} ((code.drop 3).take 2) 4096 2
shrincs_block mark := symRun {noAlias := true} ((code.drop 5).take 4) 4096 4
shrincs_block older := symRun {} ((code.drop 9).take 2) 4096 2
shrincs_block save := symRun {} ((code.drop 11).take 3) 4096 3
shrincs_block again := symRun {} ((code.drop 14).take 2) 4096 2
shrincs_block jump := symRun {} ((code.drop 16).take 1) 4096 1
variable {s t u : MachineState} {im : Image} {base : Word} {n : Nat}
end Alias29.U2752.TopTwins
