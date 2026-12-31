import FoldRoundChain
namespace Alias29.U2752.FoldRound.Cursor
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
def init : List (BitVec 32) := [0x00181813, 0x01040833]
shrincs_block first := symRun {} init 0x1000#64 3
variable {im : Image} {s : MachineState} {g : Plan} {st stop : Nat}
end Alias29.U2752.FoldRound.Cursor
