import Uniform2754LightWitnessBound
import Alias29ColumnContest

namespace Short2755.Primary.RootGame.Alias29.External.Final2754
open _root_.Alias29.Contest ShrincsGolf
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
open Reentry.Ledger2754
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

theorem ideal_of_witnesses {sizes : Sizes} (ideal : Programs sizes)
    (budget : ∃ room, Fits room ∧ 0 ≤ room + Draw2754.gain)
    (kg : ∀ h sk, 3 ≤ calls h (ideal .keygen sk))
    (events : ∀ (player : Adversary sizes) (Q : ℕ), 3 ≤ Q → Q ≤ 2^127 →
      Nonempty (EventWitness Q
        (Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment ideal player]))) :
    IdealSecure ideal := by
  intro player Q _
  by_cases low : 3 ≤ Q
  · by_cases hi : Q ≤ 2^127
    · obtain ⟨w⟩ := events player Q low hi
      exact w.bound budget low
    refine probEvent_le_one.trans ?_
    rw [ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), one_mul]
    unfold SECURITY_BITS
    exact_mod_cast (le_of_not_ge hi)
  rw [security_below_keygen_of ideal 3 kg player Q (by omega)]
  exact bot_le

#print axioms ideal_of_witnesses
end Short2755.Primary.RootGame.Alias29.External.Final2754
