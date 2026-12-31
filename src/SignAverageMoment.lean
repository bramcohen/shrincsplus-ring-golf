import HonestSignCutoff
open OracleComp OracleComp.EvalDist ShrincsGolf
open scoped BigOperators
set_option autoImplicit false
namespace Alias29.Contest
open Alias29.Cycles (cutoff)
structure AverageSign {α : Type} (p : Message → OracleComp HashSpec (RunResult α)) where
 queries : Finset Query
 covers : ∀ m, footprint (liftM (p m) : OracleComp World _) ⊆ queries
 count : Message × (queries → BitVec 256) → Nat
 dominates : ∀ m g, (evalWithAnswerFn (extend queries ∅ g) (p m)).compressions ≤ count (m,g)
 moment : (𝔼 x, blockRate BUDGET_SIGN ^ count x) ≤ (2 : ℝ)^16
namespace AverageSign
variable {α : Type} {p : Message → OracleComp HashSpec (RunResult α)}
 (model : AverageSign p)
include model in
variable (lost : OracleComp HashSpec Bool)
end AverageSign
end Alias29.Contest
namespace ShrincsGolf.Submission
open Alias29.Contest
end ShrincsGolf.Submission
