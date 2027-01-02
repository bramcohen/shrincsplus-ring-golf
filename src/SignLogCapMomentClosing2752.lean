import SignLogCapMomentTrace2752
import SignLogCapInstalled2752
import SignLogImage2752

/-! The zero-block closing premise of the concrete fresh tail.
See docs/reduction/SignerClosingWitness2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (sub)
noncomputable section
set_option autoImplicit false
open Classical

variable {D : Finset Query}

/-- Reaching the signer rejection entry leaves no compressions to charge. -/
theorem runBlocks_eq_at_reject (sk : SecretKey) (x : Sample D) {t n : ℕ}
    (hOpen : runOpen sub sk x t)
    (hPC : (runState sub sk x t).pc = 0x136c) (hn : t ≤ n) :
    runBlocks sub sk x n = runBlocks sub sk x t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have bound := (FixedSegment.sound
    (LogCap.reject LogCap.installed.exit (extend D ∅ x.2) (runState sub sk x t) hPC) d).1
  have zero := Nat.le_zero.mp bound
  unfold runBlocks runAt
  rw [split_compressions_unfinished _ _ t _ d hOpen]
  change runBlocks sub sk x t + (evalWithAnswerFn (extend D ∅ x.2)
    (Riscv.execute SignerLog.image d (runState sub sk x t))).compressions =
      runBlocks sub sk x t
  rw [zero, Nat.add_zero]

/-- Supplies the `hclosing` argument of `tail_concrete`. -/
theorem closing_concrete (sk : SecretKey) (m : Message) (i : ℕ) (j : Level)
    (r0 : (D → BitVec 256) → Prop) :
    ∀ g t, r0 g → t < CYCLE_LIMIT → runOpen sub sk ((m, g) : Sample D) t →
      (runState sub sk ((m, g) : Sample D) t).pc = 0x136c →
      (¬ LogCap.Active (i + 1) j.val ∨ ¬ LogCap.Active (i + 1) (j.val + 1)) →
      ∀ n', t ≤ n' → runBlocks sub sk ((m, g) : Sample D) n' =
        runBlocks sub sk ((m, g) : Sample D) t := by
  intro g t _ _ hOpen hPC _ n' hn
  exact runBlocks_eq_at_reject sk ((m, g) : Sample D) hOpen hPC hn

#print axioms runBlocks_eq_at_reject
#print axioms closing_concrete

end
end Alias29.U2752.LogCap.Price
