import Alias29RetryCount
namespace Alias29.Images.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot
open ShrincsGolfCandidate.M167_2832.Machine.Rv

/-! UNTESTED. The image-independent part of `Alias29StartDispatch.ctrl`: any state whose attempt counter `x18` and
round counter `x20` are zero and whose fuel register `x19` holds a total `n < 2^64` satisfies
`Count s n 26`. At `n = 2^26` this is the `Count` conjunct of `ctrl`; at `n = 2^25` it is the corresponding
statement for a shorter start. No machine block is referenced. -/

theorem count_start (s : MachineState) (n : Nat) (hn : n < 2^64)
    (h18 : s.getReg .x18 = 0#64) (h20 : s.getReg .x20 = 0#64)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 n) : Count s n 26 := by
  have e : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  unfold Count
  rw [h18,h20,h19,e]
  simp

#print axioms count_start
end Alias29.Images.Retry
