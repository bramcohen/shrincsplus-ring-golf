import HT3LoopRefresh2752
import HT3LoopMeta2752
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 1050000
variable {im : Image} {b : Word} {s t : MachineState} {g : Layout}
variable {p m n i j k q : Nat} {xs ys : Items} {c : ExecCost}
def addresses (g : Layout) : Nat → Nat → List Nat
 | _, 0 => []
 | n, k+1 => (g.a+32*n) :: addresses g (n+1) k
@[simp] theorem addresses_length (g : Layout) (n k : Nat) : (addresses g n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [addresses,List.length_cons,ih]
end Alias29.U2752.HT3.Loop
