import HonestOracleEager
import Alias29ColumnContest
import Alias29Sim
import ShrincsGolf.Programs
import RunPreservesCost
import Mathlib.Algebra.BigOperators.Expect
open OracleComp OracleComp.EvalDist ShrincsGolf
open scoped BigOperators
namespace Alias29.Contest
noncomputable section
def blockRate (budget : Nat) : ℝ := (2 : ℝ) ^ ((16 : ℝ) / budget)
structure CostBound {α : Type} (p : OracleComp HashSpec (RunResult α)) (budget : Nat) where
 queries : Finset Query
 covers : footprint (liftM p : OracleComp World (RunResult α)) ⊆ queries
 count : (queries → BitVec 256) → Nat
 dominates : ∀ g, (evalWithAnswerFn (extend queries ∅ g) p).compressions ≤ count g
 moment : (𝔼 g, blockRate budget ^ count g) ≤ (2 : ℝ) ^ 16
namespace CostBound
variable {α : Type} {p : OracleComp HashSpec (RunResult α)} {budget : Nat}
open ShrincsGolfCandidate.S2795.Machine.Base (ExecSim)
end CostBound
end
end Alias29.Contest
namespace ShrincsGolf.Submission
open Alias29.Contest
end ShrincsGolf.Submission
