import HT3LoopMeta2752
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w)
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000
variable {b : Word} {s t : MachineState} {g : Layout}
variable {p m n i j z : Nat} {xs : Items} {a : BitVec 256}
def flag (s : MachineState) (x : Nat) := (x,read s (x+28))
def refresh (s : MachineState) (xs : Items) (x : Nat) :=
 xs.map (fun item => flag s item.1) ++ [flag s x]
@[simp] theorem refresh_length (s : MachineState) (xs : Items) (x : Nat) :
  (refresh s xs x).length = xs.length+1 := by simp [refresh]
end Alias29.U2752.HT3.Loop
