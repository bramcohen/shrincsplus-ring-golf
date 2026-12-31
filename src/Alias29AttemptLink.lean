import Alias29RetryProgram
namespace Alias29.Images.Loop
open Digest Hot Retry ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
noncomputable section
set_option maxHeartbeats 95000
set_option maxRecDepth 3000
variable {A : Type} {pre : Word → Accepted → OracleComp HashSpec (Option A)}
 {tree : Word → Accepted → A → OracleComp HashSpec Status}
 {q : Word → Query} {P : Guard}
 {prepared : Word → Accepted → A → MachineState → Prop}
 {pack : MachineState → Sig → Prop}
 {s : Hot.Filter} {n k : Nat} {i : Word} {x : Accepted} {t : MachineState}
end
end Alias29.Images.Loop
