import VerifierDivideSpan
import VerifierCopyEntry
namespace Alias29.U2752.Verifier.FirstDivide
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open DivideMem ImageUnpack
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 25000
theorem extract_at : CodeAt image 6004 extract :=
 CodeAt.sub CopyHigh.unpack_at 37 18 (by decide +kernel)
variable {s u t : MachineState} {input : ShrincsGolf.Input size .verify}
end Alias29.U2752.Verifier.FirstDivide
