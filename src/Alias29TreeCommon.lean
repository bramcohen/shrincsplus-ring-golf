import Alias29PkExecution
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup
noncomputable section
set_option maxRecDepth 3400
set_option maxHeartbeats 100000
inductive Mode where
 | key
 | sign
variable {sk : SecretKey} {msg : Message} {t : MachineState}
variable {A : Type} (d : Plan A) (ctx : A → MachineState → Prop)
variable {d ctx}
end
end Alias29.Images.Tree
