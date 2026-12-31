import Alias29RvPath
import Alias29Images
namespace Alias29.Images
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
def window (a o n : Nat) : List (BitVec 32) :=
 List.ofFn fun i : Fin n => BitVec.ofNat 32 (a >>> (32*(o+i.val)))
end Alias29.Images
