import LeafAllLoop
import LeafMarkDispatch
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1100000
variable {m : Mode} {s t : MachineState} {h : Hash} {g j : Nat}
def digits (g : Nat) := 2 * LeafMark.size g + 1
def leafSteps (m : Mode) (g j : Nat) :=
 (if m = .sign then 10 else 2) + ((22 + 46 * digits g) * 22 + instructions m) + exitCost g j
def leafCycles (m : Mode) (g j : Nat) :=
 (if m = .sign then 13 else 2) +
  ((25 + 67 * digits g) * 22 + residual m + 923 * ORACLE_QUERY_RISCV_CYCLES) + exitCost g j
theorem digit_range (g : Nat) : 0 < digits g ∧ digits g ≤ 25 := by
 unfold digits LeafMark.size
 omega
structure Entry (m : Mode) (s : MachineState) (g j : Nat) : Prop where
 pc : s.pc = m.leaf
 ports : Ports s
 top : s.getReg .x8 = LeafPoly.coeff (digits g)
 dst : s.getReg .x3 = triples (12*g+j)
 leaf : s.getReg .x4 = BitVec.ofNat 64 (12*g+j)
 count : s.getReg .x7 = BitVec.ofNat 64 (LeafMark.size g)
 offset : s.getReg .x27 = BitVec.ofNat 64 j
def leafRegs : List Reg := [.x3,.x4,.x27,.x28] ++ loopRegs
def OutsideLeaf (m : Mode) (f : Nat) (p : Word) :=
 OutsideLoop m p ∧ (p.toNat < 0x80000 + 72*f ∨ 0x80000 + 72*(f+1) ≤ p.toNat)
end Alias29.U2752.LeafAll
