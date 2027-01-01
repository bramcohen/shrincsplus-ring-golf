import SignLogCapMomentTail2752
import SignLogCapInstalled2752
import SignLogCapGuard2752

/-! CERT.3.2.7. See docs/reduction/SignLogCapClosing2752.md on main.
The reject segment bounds every suffix, even if fuel expires before ECALL.
The caller in tail_concrete extracts the PC at the stage endpoint and
handles both trace statuses, so no cut-search premise is needed here. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (sub)
set_option autoImplicit false

variable {D : Finset Query} (sk : SecretKey)

/-- Once the signer reaches the rejection PC, its compression count is final. -/
theorem runBlocks_reject {x : Sample D} {t n : ℕ}
    (pc : (runState sub sk x t).pc = 0x136c) (ht : t ≤ n) :
    runBlocks sub sk x n = runBlocks sub sk x t := by
  by_cases hu : runOpen sub sk x t
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    have seg := LogCap.reject LogCap.installed.exit (hashOf x) (runState sub sk x t) pc
    have zero := Nat.eq_zero_of_le_zero (FixedSegment.sound seg d).1
    unfold runBlocks runAt
    rw [split_compressions_unfinished _ _ t _ d hu]
    exact congrArg (fun b => runBlocks sub sk x t + b) zero
  · exact runBlocks_stable sk hu ht

/-- The hclosing argument of tail_concrete, in its binder order. -/
theorem tail_closing (m : Message) (i : ℕ) (r0 : (D → BitVec 256) → Prop) (j : Level) :
    ∀ g t, r0 g → t < CYCLE_LIMIT → runOpen sub sk ((m, g) : Sample D) t →
      (runState sub sk ((m, g) : Sample D) t).pc = 0x136c →
      (¬ LogCap.Active (i + 1) j.val ∨ ¬ LogCap.Active (i + 1) (j.val + 1)) →
      ∀ n', t ≤ n' → runBlocks sub sk ((m, g) : Sample D) n' = runBlocks sub sk ((m, g) : Sample D) t := by
  intro g t _ _ _ pc _ n' ht
  exact runBlocks_reject sk pc ht

#print axioms runBlocks_reject
#print axioms tail_closing
end Alias29.U2752.LogCap.Price
