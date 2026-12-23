import Alias29RetryCount
namespace Alias29.Images.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot
open ShrincsGolfCandidate.M167_2832.Machine.Rv

/-! UNTESTED. The attempt counter `x18` is the number of attempts already made: `Count s n k` gives
`x18 = x19 - n`. For two runs with totals `x19 = 2^25` (short) and `x19 = 2^26` (long), the attempt counters
agree exactly when the long run has `2^25` more attempts remaining than the short one. -/

theorem count_offset {s : MachineState} {n k : Nat} (h : Count s n k) :
    (s.getReg .x18).toNat = (s.getReg .x19).toNat - n := by
  unfold Count at h
  omega

theorem count_offset_total {s : MachineState} {n k : Nat} (h : Count s n k) :
    (s.getReg .x18).toNat + n = (s.getReg .x19).toNat := h.1

/-- UNTESTED. Aligned offsets: short total `2^25`, long total `2^26`. -/
theorem offset_aligned {s t : MachineState} {n m k l : Nat}
    (hs : Count s n k) (ht : Count t m l)
    (h19s : (s.getReg .x19).toNat = 2^25) (h19t : (t.getReg .x19).toNat = 2^26) :
    (s.getReg .x18).toNat = (t.getReg .x18).toNat ↔ m = n + 2^25 := by
  have a := count_offset hs
  have b := count_offset ht
  unfold Count at hs ht
  omega

#print axioms count_offset
#print axioms offset_aligned
end Alias29.Images.Retry
