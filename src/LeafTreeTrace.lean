import LeafPrfBridge
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000
variable {m : Mode} {s u t : MachineState} {h : Hash} {g : Nat} {seed : BitVec 128}
def OutsideGroups (m : Mode) (g : Nat) (p : Word) :=
 LeafPoly.OutsideCoeffs p ∧ OutsideLoop m p ∧ p.toNat ≠ 0x2008 ∧
  (p.toNat < 0x80000 + 72*(12*g) ∨ 0x80000 + 72*412 ≤ p.toNat)
def partSteps (m : Mode) (g : Nat) := (TreeLeaf.groupCost g).steps + groupSteps m g
def partCycles (m : Mode) (g : Nat) := (TreeLeaf.groupCost g).cycles + groupCycles m g
def partBlocks (g : Nat) := (TreeLeaf.groupCost g).blocks + groupCalls g
end Alias29.U2752.LeafAll
