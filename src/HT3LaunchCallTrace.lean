import EvaluatedHashStep
import LeafMarkPlain
import Uniform2752AskedReads
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Asked (calls calls_bind)
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 800000
variable {m : Mode} {h : Hash} {s t u : MachineState} {j k c d : Nat}
structure CallTrace (m : Mode) (h : Hash) (s t : MachineState) (k : Nat) (xs : List Query) :
  Prop where
 path : ∀ fuel, calls h (Riscv.execute m.image (fuel+k) s) =
  xs ++ calls h (Riscv.execute m.image fuel t)
end Alias29.U2752.HT3.Launch.Group
