import LeafTreeRun
import TopCall2752
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000
def caller : Mode → Word | .keygen => 0x1148 | .sign => 0x5808
variable {m : Mode} {s t : MachineState} {h : Hash} {seed : BitVec 128}
 {ra sp : Word}
end Alias29.U2752.LeafAll
