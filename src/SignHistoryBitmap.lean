import SignGatePaid
import InitialStateZero
import Images2752
namespace Alias29.U2752.Signer.Scan.Bitmap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752
open Uniform2752.Digest (Place)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 5000
def third (fs : Loop.History Place) (p : Place) :=
 ∃ f ∈ fs, f.2 = Stage.third ∧ p.2.2.2 = f.1.2.2.2
instance (fs : Loop.History Place) (p : Place) : Decidable (third fs p) := by
 unfold third
 infer_instance
variable {fs : Loop.History Place} {s t : MachineState}
end Alias29.U2752.Signer.Scan.Bitmap
