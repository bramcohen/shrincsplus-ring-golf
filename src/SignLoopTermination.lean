import Keygen2752
import ShrincsGolf.Statements
import VerificationWholeRun
namespace Alias29.U2752.SignLoop
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
set_option autoImplicit false
structure Prices where
 entry : Nat
 scan : Nat
 attempt : Nat
 finish : Nat
structure Plan where
 blocks : Prices
 ordinary : Prices
structure Registers where
 index : Reg
 limit : Reg
 used : Reg
namespace Registers
def start (r : Registers) (fuel : Nat) (s : MachineState) :=
 s.getReg r.index = 0#64 ∧ (s.getReg r.limit).toNat = fuel ∧ s.getReg r.used = 0#64
def advance (r : Registers) (s t : MachineState) (retry : Bool) :=
 t.getReg r.index = s.getReg r.index + 1 ∧ t.getReg r.limit = s.getReg r.limit ∧
 t.getReg r.used = if retry then s.getReg r.used + 1 else s.getReg r.used
def left (r : Registers) (slots n k : Nat) (s : MachineState) :=
 (s.getReg r.index).toNat + n = (s.getReg r.limit).toNat ∧
 (s.getReg r.used).toNat + k = slots
end Registers
variable {im : Image} {p : Plan} {r : Registers} {slots fuel : Nat}
 {ready : MachineState → Prop} {s : Submission}
end Alias29.U2752.SignLoop
