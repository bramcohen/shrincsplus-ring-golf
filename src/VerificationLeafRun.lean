import VerificationLeafEdit
namespace Alias29.U2752.LeafDispatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open VerifyPlan (candidate)
set_option autoImplicit false
set_option maxRecDepth 4000
open VerifyStages
structure Output (s t : MachineState) (a : Answer) : Prop where
 pc : t.pc = s.pc + 56#64
 answer : Reply t a
 frame : Frame s t
def ordinary (i : Fin 4) := if candidate.doubled i then 12 else 4
variable {im : Image} {s : MachineState} {p : Packet}
end Alias29.U2752.LeafDispatch
