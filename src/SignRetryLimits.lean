import RetryBudget25
import Alias29Cycles
import TerminationCases
import VerificationResidual

/-! Compare the wide and tight retry estimates with the public cycle
formulas. The numbers below do not change the signer or assert that the
candidate implements a cutoff. -/

namespace Alias29.SignRetry
open Short2755.Primary.RootGame.RetryBudget (R D loss perRequest25)
open ShrincsGolf
set_option exponentiation.threshold 512

/-- The arithmetic of Uniform2754FinalScan.allowance, with the effective
retry exponent required by Uniform2754FinalRetry.lower. -/
def wide (fuel slots cached : Nat) : ℚ :=
  R ^ fuel + (1/8192 : ℚ) ^ (slots - cached)

/-- Thirty effective wide retries have the same rejection term as
twenty-six tight ones. This leaves room for the separate cutoff loss. -/
theorem wide_tail {fuel slots cached : Nat} (hn : 2^25 ≤ fuel)
    (hk : 30 + cached ≤ slots) : wide fuel slots cached ≤ 1 / 2^389 := by
  have h : (1/8192 : ℚ)^30 = D^26 := by decide +kernel
  refine le_trans ?_ perRequest25
  unfold wide loss
  rw [← h]
  exact add_le_add
    (pow_le_pow_of_le_one (by decide +kernel : 0 ≤ R) (by decide +kernel) hn)
    (pow_le_pow_of_le_one (by decide +kernel) (by decide +kernel) (by omega))

/-- Even with unlimited fuel, 29 or fewer effective slots leave the
second term alone above the per-message target. This concerns the bound,
without asserting a lower bound on the probability of actual failures. -/
theorem wide_iff {fuel : Nat} (hn : 2^25 ≤ fuel) (slots cached : Nat) :
    wide fuel slots cached ≤ 1 / 2^384 ↔ 30 + cached ≤ slots := by
  constructor
  · intro h
    by_contra small
    have bad : 1 / (2 : ℚ)^384 < (1/8192 : ℚ)^29 := by decide +kernel
    have le : (1/8192 : ℚ)^29 ≤ (1/8192 : ℚ)^(slots - cached) :=
      pow_le_pow_of_le_one (by decide +kernel) (by decide +kernel) (by omega)
    exact (not_le_of_gt bad) (le.trans ((le_add_of_nonneg_left
      (pow_nonneg (by decide +kernel : 0 ≤ R) fuel)).trans h))
  · exact fun hk => (wide_tail hn hk).trans (by decide +kernel)

theorem wide_five {fuel : Nat} (hn : 2^25 ≤ fuel) (slots : Nat) :
    (∀ cached ≤ 5, wide fuel slots cached ≤ 1 / 2^384) ↔ 35 ≤ slots := by
  simp only [wide_iff hn]
  exact ⟨fun h => h 5 le_rfl, fun h _ hc => by omega⟩

/-- Ordinary allowance in the cutoff inequality of Alias29.Cycles.fixed,
using 130 cycles for each compression and 16 more in the residual. -/
def ordinary (blocks fuel slots : Nat) :=
  16 * blocks + Cycles.onceAux + 130 * fuel + slots * (Cycles.attemptAux + 25000000) + 1000000

def capped (fuel slots : Nat) :=
  ORACLE_QUERY_RISCV_CYCLES * Cycles.cutoff + ordinary Cycles.cutoff fuel slots

theorem cycle_windows (k : Nat) :
    (Cycles.sign (2^25) k < CYCLE_LIMIT ↔ k ≤ 30) ∧
    (Cycles.sign (2^26) k < CYCLE_LIMIT ↔ k ≤ 26) ∧
    (capped (2^25) k < CYCLE_LIMIT ↔ k ≤ 49) ∧
    (capped (2^26) k < CYCLE_LIMIT ↔ k ≤ 45) := by
  unfold capped ordinary Cycles.sign
  rw [show Cycles.attempt = 7431667 by decide +kernel,
      show Cycles.attemptAux = 991986495 by decide +kernel,
      show Cycles.once = 491160 by decide +kernel,
      show Cycles.onceAux = 104772528 by decide +kernel]
  unfold Cycles.cutoff ORACLE_QUERY_RISCV_CYCLES CYCLE_LIMIT
  omega

theorem capped_35 :
    capped (2^25) 35 = 53868303767 ∧ capped (2^26) 35 = 58230379927 ∧
    capped (2^26) 35 + 10489096809 = CYCLE_LIMIT := by decide +kernel

/-- Any run meeting the local allowances fits the cutoff model. -/
theorem cycles_le {r : Riscv.Execution} {fuel slots : Nat}
    (hb : r.compressions ≤ Cycles.cutoff)
    (ho : r.residual ≤ ordinary r.compressions fuel slots) :
    r.cycles ≤ capped fuel slots := by
  unfold capped ordinary Riscv.Execution.residual ORACLE_QUERY_RISCV_CYCLES at *
  omega

#print axioms wide_tail
#print axioms wide_iff
#print axioms wide_five
#print axioms cycle_windows
#print axioms capped_35
#print axioms cycles_le
end Alias29.SignRetry

namespace ShrincsGolf.Submission
open OracleComp Alias29.SignRetry

/-- Package the three cycle checks for any valid signature size. The signer
bounds must hold even on faults and failed runs. -/
theorem termination_of_sign_cutoff (s : Submission) {C fuel slots : Nat}
    (valid : s.sizes.Valid)
    (ceiling : C ≤ s.sizes.signature * VERIFICATION_CYCLES_PER_BYTE)
    (verify : s.VerificationCycles C)
    (keygen : ∀ (h : Hash) (i : Input s.sizes .keygen),
      (evalWithAnswerFn h (s.run .keygen i)).cycles < CYCLE_LIMIT)
    (allowed : capped fuel slots < CYCLE_LIMIT)
    (sign : ∀ (h : Hash) (i : Input s.sizes .sign),
      let r := evalWithAnswerFn h (Riscv.execute (s.image .sign) CYCLE_LIMIT
        (initialState s .sign i))
      r.compressions ≤ Alias29.Cycles.cutoff ∧ r.residual ≤ ordinary r.compressions fuel slots) :
    s.Termination := by
  refine s.termination_of_cases keygen ?_ ?_
  · intro h input
    rw [s.run_cycles]
    exact lt_of_le_of_lt (cycles_le (sign h input).1 (sign h input).2) allowed
  · intro h input
    have le := (verify h input).trans ceiling
    exact lt_of_le_of_lt (le.trans (Nat.mul_le_mul_right _ valid)) (by decide +kernel)

#print axioms termination_of_sign_cutoff
end ShrincsGolf.Submission
