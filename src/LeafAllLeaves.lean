import LeafAllStart
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000
variable {m : Mode} {s t : MachineState} {h : Hash} {g j : Nat}
def afterPC (m : Mode) (g : Nat) (ret : Word) :=
 if g < 34 then m.group else ret &&& ~~~1#64
def OutsideLeaves (m : Mode) (g j : Nat) (p : Word) :=
 OutsideLoop m p ∧ (p.toNat < 0x80000 + 72*(12*g+j) ∨
  0x80000 + 72*(12*g+LeafMark.size g) ≤ p.toNat)
def ordinarySteps (m : Mode) (g : Nat) :=
 (if m = .sign then 10 else 2) + ((22 + 46 * digits g) * 22 + instructions m) + 22
def ordinaryCycles (m : Mode) (g : Nat) :=
 (if m = .sign then 13 else 2) +
  ((25 + 67 * digits g) * 22 + residual m + 923 * ORACLE_QUERY_RISCV_CYCLES) + 22
def extra (g : Nat) := if g < 34 then 2 else 3
end Alias29.U2752.LeafAll
