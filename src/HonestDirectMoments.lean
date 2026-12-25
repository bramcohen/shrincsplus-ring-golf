import HonestOracleEager
import HonestCompressionBlocks
import HonestKeygenCharge

/-! Section 3.3. Reduce the two honest moments to the marginal laws of
the direct programs. The programs may use the same hash queries. Keygen
is always charged. If keygen fails the honest sign cost is zero. -/

open OracleComp OracleComp.EvalDist ShrincsGolf

namespace Alias29.Contest

/-- The exponential weight in the competition statement. -/
noncomputable def blockPrice (budget n : Nat) : ENNReal :=
  (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / budget)

theorem blockPrice_mono (budget : Nat) {n k : Nat} (h : n ≤ k) :
    blockPrice budget n ≤ blockPrice budget k := by
  apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity)) (by positivity)

/-- Compare two experiments by running them with one table covering both.
The pointwise inequality may depend on the hash function. -/
theorem expectedValue_oracle_le {α β : Type} (p : OracleComp HashSpec α)
    (q : OracleComp HashSpec β) (f : α → ENNReal) (g : β → ENNReal)
    (bound : ∀ h : Hash, f (evalWithAnswerFn h p) ≤ g (evalWithAnswerFn h q)) :
    expectedValue (withRandomOracle p) f ≤ expectedValue (withRandomOracle q) g := by
  classical
  let D := footprint (liftM p : OracleComp World α) ∪ footprint (liftM q : OracleComp World β)
  rw [expectedValue_congr (evalSPMF_ext_iff.mp (withRandomOracle_eager p D Finset.subset_union_left)),
    expectedValue_congr (evalSPMF_ext_iff.mp (withRandomOracle_eager q D Finset.subset_union_right)),
    expectedValue_map, expectedValue_map]
  exact expectedValue_mono _ fun t => bound (extend D ∅ t)

#print axioms blockPrice_mono
#print axioms expectedValue_oracle_le
end Alias29.Contest

namespace ShrincsGolf.Submission
open Alias29.Contest
open ShrincsGolfCandidate.S2795.Machine.Base (ExecSim)

/-- No message or verification trace is needed to price key generation. -/
theorem keygenMoment_eq_direct (s : Submission) (sk : SecretKey) :
    s.budgetMoment sk .keygen BUDGET_KEYGEN =
      expectedValue (withRandomOracle (s.run .keygen sk))
        (fun r => blockPrice BUDGET_KEYGEN r.compressions) := by
  rw [budgetMoment, expectedValue_bind]
  have each (m : Message) :
      expectedValue (withRandomOracle (s.honest sk m))
        (fun r => blockPrice BUDGET_KEYGEN (r.compressions .keygen)) =
        expectedValue (withRandomOracle (s.run .keygen sk))
          (fun r => blockPrice BUDGET_KEYGEN r.compressions) := by
    apply le_antisymm
    · apply expectedValue_oracle_le
      intro h
      rw [s.honest_keygen_charge]
    · apply expectedValue_oracle_le
      intro h
      rw [s.honest_keygen_charge]
  change expectedValue ($ᵗ Message : ProbComp Message) (fun m =>
    expectedValue (withRandomOracle (s.honest sk m))
      (fun r => blockPrice BUDGET_KEYGEN (r.compressions .keygen))) = _
  simp_rw [each]
  exact expectedValue_const (probFailure_uniformSample Message) _

/-- The inequality includes failed signing runs and a possible keygen failure. -/
theorem signMoment_le_direct (s : Submission) (sk : SecretKey) :
    s.budgetMoment sk .sign BUDGET_SIGN ≤
      expectedValue ($ᵗ Message : ProbComp Message) fun m =>
        expectedValue (withRandomOracle (s.run .sign (sk, m)))
          (fun r => blockPrice BUDGET_SIGN r.compressions) := by
  rw [budgetMoment, expectedValue_bind]
  apply expectedValue_mono
  intro m
  apply expectedValue_oracle_le
  intro h
  apply blockPrice_mono
  cases hk : (evalWithAnswerFn h (s.run .keygen sk)).output with
  | none => rw [s.honest_sign_charge_of_keygen_failed h sk m hk]; exact Nat.zero_le _
  | some pk => rw [s.honest_sign_charge_of_reached h sk m pk hk]

/-- When keygen succeeds on all hashes, replacing the sign experiment by
the direct signer preserves its moment exactly. -/
theorem signMoment_eq_direct (s : Submission) (sk : SecretKey)
    (ok : ∀ h : Hash, ∃ pk, (evalWithAnswerFn h (s.run .keygen sk)).output = some pk) :
    s.budgetMoment sk .sign BUDGET_SIGN =
      expectedValue ($ᵗ Message : ProbComp Message) fun m =>
        expectedValue (withRandomOracle (s.run .sign (sk, m)))
          (fun r => blockPrice BUDGET_SIGN r.compressions) := by
  refine le_antisymm (s.signMoment_le_direct sk) ?_
  rw [budgetMoment, expectedValue_bind]
  apply expectedValue_mono
  intro m
  apply expectedValue_oracle_le
  intro h
  obtain ⟨pk, hk⟩ := ok h
  rw [s.honest_sign_charge_of_reached h sk m pk hk]
  exact le_rfl

/-- The keygen counterpart to `honest_sign_le_calls_add`. Keygen is reached
even when it returns no public key. -/
theorem honest_keygen_eq_calls_add (s : Submission) (h : Hash)
    (sk : SecretKey) (m : Message) {β : Type} {ideal : OracleComp HashSpec β}
    {R : Riscv.Execution → β → Nat → Nat → Prop}
    (sim : ExecSim R (Riscv.execute (s.image .keygen) CYCLE_LIMIT
      (initialState s .keygen sk)) ideal) :
    (evalWithAnswerFn h (s.honest sk m)).compressions .keygen =
      calls h ideal + extraBlocks h ideal := by
  rw [s.honest_keygen_charge, s.run_compressions h .keygen sk, Riscv.execute_compressions,
    sim.compBlocks_eq, compBlocks_eq_calls_add]

#print axioms keygenMoment_eq_direct
#print axioms signMoment_le_direct
#print axioms signMoment_eq_direct
#print axioms honest_keygen_eq_calls_add
end ShrincsGolf.Submission
