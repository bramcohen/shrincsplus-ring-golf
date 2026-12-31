import TopBatchNextData
namespace Alias29.U2752.TopBatch.Next
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1100000
variable {g : Layout} {s t u : MachineState} {i j k : Nat} {xs : Items}
def extend (g : Layout) (s : MachineState) (xs : Items) (k : Nat) :=
 xs ++ singleton s g.a k
@[simp] theorem extend_length (g : Layout) (s : MachineState) (xs : Items) (k : Nat) :
  (extend g s xs k).length = xs.length + 1 := by simp [extend,singleton]
end Alias29.U2752.TopBatch.Next
