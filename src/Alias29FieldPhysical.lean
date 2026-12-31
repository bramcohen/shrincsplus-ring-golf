import Alias29FieldMeta
namespace Alias29.Images.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot Digest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxHeartbeats 70000
set_option maxRecDepth 3200
theorem toWord {w : Word} {n : Nat} (h : w.toNat = n) : w = BitVec.ofNat 64 n := by
 rw [←h,BitVec.ofNat_toNat,BitVec.setWidth_eq]
end Alias29.Images.Fields
