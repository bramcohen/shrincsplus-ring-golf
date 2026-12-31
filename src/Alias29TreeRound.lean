import Alias29TreeInvariant
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
noncomputable section
set_option maxHeartbeats 125000
set_option maxRecDepth 3800
structure Routines where
 coeff : Nat → OracleComp HashSpec (List Nat)
 node : Nat → List Nat → OracleComp HashSpec Value
 taped : MachineState → Nat → List Nat → Prop
 retains : ∀ {s t j xs}, CoeffSame s t → taped s j xs → taped t j xs
variable {d : Routines} {m : Mode} {sk : SecretKey} {s t : MachineState} {i : Nat} {xs : List Value}
 {old co : List Nat}
end
end Alias29.Images.Tree
