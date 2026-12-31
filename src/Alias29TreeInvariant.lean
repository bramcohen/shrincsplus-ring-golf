import Alias29TreeStep
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 3400
set_option maxHeartbeats 115000
def CoeffSame (s t : MachineState) := ∀ a : Word, 23552 ≤ a.toNat → a.toNat < 24576 → t.getMem a = s.getMem a
abbrev Value := Word × Word × Word
variable {m : Mode} {sk : SecretKey} {s t u : MachineState} {i : Nat} {xs : List Value}
end Alias29.Images.Tree
