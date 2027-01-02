import SearchDiffProposal2752
import ShrinkCostDiff2752
import Alias29SearchRows
namespace Alias29.SearchCost.T0
open Alias29.SearchCost
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 100000
private abbrev L := SearchDiffProposal2752.level 18446798701602677395
private abbrev F := full 200
private abbrev C (a b : Nat) (x y z : List Nat) (m : Nat) := lev 18446798701602677395 a b x y z = true ∧ m < (F z).length
def tips := List.replicate 11 S
def v1 : List Nat := eval% L 0 10 92 tips tips []
theorem lev1 : C 0 10 tips tips v1 92 := by decide +kernel
def v2 : List Nat := eval% L 5 92 112 (F v1) (F v1) []
theorem lev2 : C 5 92 (F v1) (F v1) v2 112 := by decide +kernel
def v3 : List Nat := eval% L 5 112 201 (F v2) (F v2) []
theorem lev3 : C 5 112 (F v2) (F v2) v3 201 := by decide +kernel
def v4 : List Nat := eval% L 6 201 402 (F v3) (F v3) []
theorem lev4 : C 6 201 (F v3) (F v3) v4 404 := by decide +kernel
def v5 : List Nat := eval% L 7 404 609 (F v4) (F v4) []
theorem lev5 : C 7 404 (F v4) (F v4) v5 966 := by decide +kernel
def v6 : List Nat := eval% L 9 966 701 (F v5) (F v5) []
theorem lev6 : C 9 966 (F v5) (F v5) v6 1473 := by decide +kernel
def v7 : List Nat := eval% L 8 1473 1044 (F v6) (F v6) []
theorem lev7 : C 8 1473 (F v6) (F v6) v7 7668 := by decide +kernel
def J : Jn := ⟨6,7668,395721380694473122601079779273314363710,272706130316280,272706130316305,18446739812677249685,18446744073741047958,20372571499873726139,24453560281833538841⟩
theorem root : rtU 18446798701602677371 18446798701602677395 J (F v7) (F v7) = true := by decide +kernel
theorem fee : (24453560281833538841+1099511627777)*10^10 ≤ pwL 18446798701602677371 16 33533 * 12003181686 := by decide +kernel
#print axioms root
#print axioms fee
end Alias29.SearchCost.T0
