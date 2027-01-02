import SearchProposal2752
import ShrinkCostDiff2752
import Alias29SearchRows
namespace Uniform2754.U4
open Alias29.SearchCost
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 100000
def owners : List Nat := eval% SearchProposal2752.owners 25 616
def v3 : List Nat := eval% SearchProposal2752.level 8 616 654 owners []
theorem lev3 : lev 18446798701602677395 8 616 owners owners v3 = true ∧ 1183 < (full 200 v3).length := by decide +kernel
def v2 : List Nat := eval% SearchProposal2752.level 9 1183 798 (full 200 v3) []
theorem lev2 : lev 18446798701602677395 9 1183 (full 200 v3) (full 200 v3) v2 = true ∧ 2319 < (full 200 v2).length := by decide +kernel
def v1 : List Nat := eval% SearchProposal2752.level 9 2319 1091 (full 200 v2) []
theorem lev1 : lev 18446798701602677395 9 2319 (full 200 v2) (full 200 v2) v1 = true ∧ 9667 < (full 200 v1).length := by decide +kernel
def J : Jn := ⟨7,9667,406732584240120397706884074318359686830,281814411383153,281814411383178,18446741872034725462,18446744073726369321,20230993310245519078,24152639953354418959⟩
theorem root : rtU 18446798701602677371 18446798701602677395 J (full 200 v1) (full 200 v1) = true := by decide +kernel
theorem fee : (J.R + 2^40+1)*10^10 ≤ pwL 18446798701602677371 16 31179 * 11938438556 := by decide +kernel
#print axioms lev3
#print axioms lev2
#print axioms lev1
#print axioms root
#print axioms fee
end Uniform2754.U4
