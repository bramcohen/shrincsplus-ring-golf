import Alias29Trial
import Alias29Sim
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxHeartbeats 450000
set_option maxRecDepth 4000
theorem takeBits (a : BitVec 256) (off n : Nat) (hn : n ≤ 64) :
  (a.extractLsb' off 64 >>> n) = (a.extractLsb' (off+n) (64-n)).zeroExtend 64 := by
 apply BitVec.eq_of_getLsbD_eq_iff.mpr
 intro i hi
 simp only [BitVec.zeroExtend, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
  hi, decide_true, Bool.true_and, Nat.add_assoc, show n+i < 64 ↔ i < 64-n by omega]
end Alias29.Images.Hot
