import TopBatchOutput2752
namespace Alias29.U2752.TopBatch.Next
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
structure Layout where
 f : Nat
 a : Nat
 r : Nat
 d : Nat
 cap : Nat
 kids : Nat
 l : Nat
 m : Nat
 q : Nat
 n : Nat
 frame : 64 ≤ f ∧ f%4 = 0 ∧ f+64 ≤ kids
 children : kids%4 = 0 ∧ kids+128 ≤ a
 slots : a%4 = 0 ∧ a+32*r ≤ d
 array : d%4 = 0 ∧ d+4*cap ≤ 2^24
 left : l%4 = 0 ∧ d+4*cap ≤ l ∧ l+4*m ≤ 2^24
 right : q%4 = 0 ∧ d+4*cap ≤ q ∧ q+4*n ≤ 2^24
variable {g : Layout} {s t : MachineState} {i j p : Nat} {xs : Items}
end Alias29.U2752.TopBatch.Next
