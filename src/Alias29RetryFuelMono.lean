import Alias29RetryProgram
namespace Alias29.Images.Loop
open Digest Hot Retry ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

/-! UNTESTED. Resource ordering for the retry loop: `Loop.fuel n k = 119*n + k*(130*7431667+992066495)` is monotone
in both the attempt count `n` and the round count `k`, so a shorter service (for instance `n = 2^25`) has a
fuel budget at most that of the longer one (`n = 2^26`). A statement about budgets only; no execution
equivalence between the two runs is claimed. -/

theorem fuel_mono {n m k l : Nat} (hn : n ≤ m) (hk : k ≤ l) : fuel n k ≤ fuel m l := by
  unfold fuel
  have := Nat.mul_le_mul_right (130*7431667+992066495) hk
  omega

theorem fuel_short_le_long (k : Nat) : fuel (2^25) k ≤ fuel (2^26) k :=
  fuel_mono (by norm_num) le_rfl

#print axioms fuel_mono
#print axioms fuel_short_le_long
end Alias29.Images.Loop
