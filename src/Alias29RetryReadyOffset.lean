import Alias29RetryState
namespace Alias29.Images.Loop
open _root_.Alias29.Digest _root_.Alias29.Images _root_.Alias29.Images.Hot _root_.Alias29.Images.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
noncomputable section
set_option maxHeartbeats 90000
set_option maxRecDepth 3400

/-! UNTESTED. In a `State`, the nonce index `i` is the attempt counter `x18`, so `i.toNat + n` equals the fuel
total `x19`; for a total at most `2^26` (in particular `2^25`) and `n > 0`, the next index `i + 1` does not wrap. -/

variable {q : Word → Query} {s : Hot.Filter} {n k : Nat} {i : Word} {u : MachineState}

theorem state_offset (r : State q s n k i u) : i.toNat + n = (u.getReg .x19).toNat := by
  have h := r.count
  have c := r.counter
  unfold Retry.Count at h
  rw [c] at h
  exact h.1

theorem state_succ (r : State q s n k i u) (hn : 0 < n) (hT : (u.getReg .x19).toNat ≤ 2^26) :
    (i+1).toNat = i.toNat + 1 := by
  have h := state_offset r
  have h1 : (1 : Word).toNat = 1 := rfl
  rw [BitVec.toNat_add, h1]
  exact Nat.mod_eq_of_lt (by omega)

#print axioms state_offset
#print axioms state_succ
end
end Alias29.Images.Loop
