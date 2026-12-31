import Alias29Load
import Alias29Images
namespace Alias29.Images
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 250000
set_option maxRecDepth 3200
def At (s : MachineState) (base : Nat) (xs : List Byte) :=
 ∀ j : Nat, ∀ h : j < xs.length, s.getByte (BitVec.ofNat 64 (base+j)) = xs[j]
theorem At.left {s : MachineState} {b : Nat} {l r : List Byte} (h : At s b (l++r)) :
  At s b l := by
 intro i hi
 have hi' : i < (l++r).length := by rw [List.length_append];omega
 rw [h i hi',List.getElem_append_left hi]
theorem At.right {s : MachineState} {b : Nat} {l r : List Byte} (h : At s b (l++r)) :
  At s (b+l.length) r := by
 intro i hi
 have hi' : l.length+i < (l++r).length := by rw [List.length_append];omega
 rw [Nat.add_assoc,h _ hi', List.getElem_append_right (by omega)]
 simp only [Nat.add_sub_cancel_left]
end Alias29.Images
