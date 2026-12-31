import SearchDiffProposal2752
import ShrinkCostDiff2752
import Alias29SearchRows
namespace Alias29.SearchCost.T4
open Alias29.SearchCost
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 100000
def tips := List.replicate 423 S
def v1 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 7 422 636 tips tips []
theorem lev1 : lev 18446798701602677395 7 422 tips tips v1 = true ∧ 1096 < (full 200 v1).length := by decide +kernel
def v2 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 9 1096 763 (full 200 v1) (full 200 v1) []
theorem lev2 : lev 18446798701602677395 9 1096 (full 200 v1) (full 200 v1) v2 = true ∧ 1965 < (full 200 v2).length := by decide +kernel
def v3 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 9 1965 1020 (full 200 v2) (full 200 v2) []
theorem lev3 : lev 18446798701602677395 9 1965 (full 200 v2) (full 200 v2) v3 = true ∧ 6839 < (full 200 v3).length := by decide +kernel
def J : Jn := ⟨6,6839,406732584240120397706884074318359686830,281814411383153,281814411383178,18446739670360424861,18446744073743187025,19460533830742459887,23232831908256488618⟩
theorem root : rtU 18446798701602677371 18446798701602677395 J (full 200 v3) (full 200 v3) = true := by decide +kernel
theorem fee : (23232831908256488618+1099511627777)*10^10 ≤ pwL 18446798701602677371 16 18067 * 11938438556 := by decide +kernel
#print axioms lev1
#print axioms lev2
#print axioms lev3
#print axioms root
#print axioms fee
end Alias29.SearchCost.T4
