import SearchDiffProposal2752
import ShrinkCostDiff2752
import Alias29SearchRows
namespace Alias29.SearchCost.T2
open Alias29.SearchCost
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 100000
def tips := List.replicate 11 S
def v1 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 0 10 99 tips tips []
theorem lev1 : lev 18446798701602677395 0 10 tips tips v1 = true ∧ 99 < (full 200 v1).length := by decide +kernel
def v2 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 5 99 120 (full 200 v1) (full 200 v1) []
theorem lev2 : lev 18446798701602677395 5 99 (full 200 v1) (full 200 v1) v2 = true ∧ 120 < (full 200 v2).length := by decide +kernel
def v3 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 5 120 216 (full 200 v2) (full 200 v2) []
theorem lev3 : lev 18446798701602677395 5 120 (full 200 v2) (full 200 v2) v3 = true ∧ 216 < (full 200 v3).length := by decide +kernel
def v4 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 6 216 425 (full 200 v3) (full 200 v3) []
theorem lev4 : lev 18446798701602677395 6 216 (full 200 v3) (full 200 v3) v4 = true ∧ 450 < (full 200 v4).length := by decide +kernel
def v5 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 7 450 656 (full 200 v4) (full 200 v4) []
theorem lev5 : lev 18446798701602677395 7 450 (full 200 v4) (full 200 v4) v5 = true ∧ 1193 < (full 200 v5).length := by decide +kernel
def v6 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 9 1193 795 (full 200 v5) (full 200 v5) []
theorem lev6 : lev 18446798701602677395 9 1193 (full 200 v5) (full 200 v5) v6 = true ∧ 2294 < (full 200 v6).length := by decide +kernel
def v7 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 9 2294 1083 (full 200 v6) (full 200 v6) []
theorem lev7 : lev 18446798701602677395 9 2294 (full 200 v6) (full 200 v6) v7 = true ∧ 9318 < (full 200 v7).length := by decide +kernel
def J : Jn := ⟨6,9318,395721380694473122601079779273314363710,272706130316280,272706130316305,18446739812677249685,18446744073741047958,20538859571019089668,24653158814199871457⟩
theorem root : rtU 18446798701602677371 18446798701602677395 J (full 200 v7) (full 200 v7) = true := by decide +kernel
theorem fee : (24653158814199871457+1099511627777)*10^10 ≤ pwL 18446798701602677371 16 36278 * 12003181686 := by decide +kernel
#print axioms lev1
#print axioms lev2
#print axioms lev3
#print axioms lev4
#print axioms lev5
#print axioms lev6
#print axioms lev7
#print axioms root
#print axioms fee
end Alias29.SearchCost.T2
