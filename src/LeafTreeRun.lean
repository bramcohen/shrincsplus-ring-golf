import LeafTreeTrace
import TreeLeafPrf2752
import EvaluatedExecuteSplit
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000
variable {m : Mode} {s t : MachineState} {h : Hash} {g : Nat} {seed : BitVec 128}
def treeSteps (m : Mode) := if m = .sign then 31165283 else 29215287
def treeCycles (m : Mode) := if m = .sign then 88986548 else 87035316
theorem tree_prices (m : Mode) :
  7 + Fold.total (partSteps m) 0 35 = treeSteps m ∧
  7 + Fold.total (partCycles m) 0 35 = treeCycles m ∧
  0 + Fold.total partBlocks 0 35 = 380723 := by
 cases m <;> decide +kernel
end Alias29.U2752.LeafAll
