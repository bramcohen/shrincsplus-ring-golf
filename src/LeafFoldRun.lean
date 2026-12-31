import LeafFoldSelect
import LeafMarkPlain
namespace Alias29.U2752.LeafMark.Fold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery_blocks)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000
variable {m : Mode} {s t : MachineState} {f k : Nat}
def roundSteps (m : Mode) (i : Fin 9) (k : Nat) :=
 leftCost m + 22 + steps i k
def roundCycles (m : Mode) (i : Fin 9) (k : Nat) :=
 leftCost m + 24 + cycles i k + ORACLE_QUERY_RISCV_CYCLES
def modified : List Reg := [.x6,.x9,.x13,.x14,.x15,.x20,.x21,.x22,.x24,.x29]
def total (price : Nat → Nat) (k : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => price k + total price (k+1) n
structure Done (m : Mode) (s t : MachineState) (f : Nat) (i : Fin 9) : Prop where
 pc : t.pc = if 13+i.val+1 < 22 then m.chain else m.tailPC
 digit : t.getReg .x9 = BitVec.ofNat 64 (13+i.val+1)
 ptr : Pointers m t (index f (13+i.val+1) 0)
 regs : RegsPreserved modified s t
 lo : t.getMem (endpointAddr (13+i.val)) = t.getReg .x13
 mid : t.getMem (endpointAddr (13+i.val) + 8) = t.getReg .x14
 hi : t.getMem (endpointAddr (13+i.val) + 16) = t.getReg .x15
 frame : ∀ a, Outside m a → a ≠ endpointAddr (13+i.val) → a ≠ endpointAddr (13+i.val) + 8 →
  a ≠ endpointAddr (13+i.val) + 16 → t.getMem a = s.getMem a
def chainSteps (m : Mode) (i : Fin 9) := total (roundSteps m i) 0 42 + (leftCost m + 10)
def chainCycles (m : Mode) (i : Fin 9) := total (roundCycles m i) 0 42 + (leftCost m + 13)
end Alias29.U2752.LeafMark.Fold
