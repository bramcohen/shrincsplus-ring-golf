import SignLogExitLink2752
import SignLogCapFrame2752

/-! The pre-retry frame does not depend on the slot-test implementation. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false

structure FailurePrefix (h : Hash) (w : MachineState) (f : Stage) (b : ℕ) : Prop where
  path : ∃ t j, ExitLink image h w t j ∧ j + 45 ≤ b ∧ t.pc = failurePC f ∧
    RetryFrame w t ∧ ∀ q, SavedPath.region q → t.getMem q = w.getMem q

theorem region_band {q : Word} (mem : Refusal.Region q) :
    0x58000 ≤ q.toNat ∧ q.toNat < 0x70000 := by
  rcases mem with h | h | ⟨i,hi,rfl⟩
  · omega
  · omega
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega

#print axioms region_band
end Alias29.U2752.SignerLog.Scan
