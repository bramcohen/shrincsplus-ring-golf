import SignRetryPrefix2752
import Assembly2752
import HonestTopBudget

/-! Section 3.2. Use the prefix-weighted sign tail in the public failure
budget. The signing moment and the shared key probability are separate
proofs. -/

namespace Uniform2752.RetryPrefix
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist
open Alias29.Contest Alias29.U2752 Alias29.U2752.SignLoop
open Uniform2752.Loop (Job)
noncomputable section
set_option autoImplicit false

/-- The shared key event is charged once. The 2⁻³⁹⁵ message allowance
uses the counter simulation only outside that event. -/
def averageOfRuns {Pl Out : Type} {sub : Submission} {p : Plan}
    (key : sub.layout.secretKey = 0) (addr : sub.layout.message = 48)
    (valid : LayoutValid sub.layout sub.sizes (sub.image .sign))
    (small : (sub.image .sign).byteSize < MAX_PROGRAM_BYTES)
    (model : ∀ sk : SecretKey, AverageSign (fun m => sub.run .sign (sk,m)))
    (lost : SecretKey → OracleComp HashSpec Bool)
    (prob : ∀ sk, Pr[fun b => b = true | withRandomOracle (lost sk)] ≤ 717 / 2^142)
    (job : SecretKey → Message → Job Pl Out)
    (frame : ∀ sk m, Signing sub sk m (lost sk) (job sk m) (2^25) 26)
    (run : ∀ sk m h, evalWithAnswerFn h (lost sk) = false →
      Counter.Run (sub.image .sign) h p (2^25) 26
        (driver (job sk m) m (initialState sub .sign (sk,m)) (2^25) h) []
        (initialState sub .sign (sk,m)))
    (room : p.cycles (2^25) 26 < CYCLE_LIMIT) :
    AverageEvidence sub where
  model := model
  lost := lost
  eK := 717 / 2^142
  key := prob
  failures := by
    refine .direct (1 / 2^395) ?_ ?_
    · intro sk m
      exact (frame sk m).run_failure_le key addr valid small (run sk m) room
    · rw [Submission.top_search_frames]
      exact mul_le_of_le_one_left' (ENNReal.div_le_of_le_mul (by norm_num))

#print axioms averageOfRuns
end
end Uniform2752.RetryPrefix
