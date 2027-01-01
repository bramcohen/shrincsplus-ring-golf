import SearchProposal2752
import ShrinkCostDiff2752
import Alias29SearchRows
namespace Uniform2754.U5
open Alias29.SearchCost
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 100000
def owners : List Nat := eval% SearchProposal2752.owners 17 274
def v4 : List Nat := eval% SearchProposal2752.level 8 274 162 owners []
theorem lev4 : lev 18446798701602677395 8 274 owners owners v4 = true ∧ 162 < (full 200 v4).length := by decide +kernel
def v3 : List Nat := eval% SearchProposal2752.level 4 162 654 (full 200 v4) (ShrinkCostDiff2752.read 80 0xe5e1b357a19e1fd6646b3454016e49fa92cc359febd6726911847b2d703034ef7299734f27f0c2627b9ead5a5dbdb41362ac541221c3eb0a22747cf8b6b441fcfaabc5e5a264dac14053e5d32c6120f0330fc988910c15dac994c7d068cb9c1cf9e1d199e0853d39c39c36adc5e5599d2d8e478b9441687d4bd8eaade21885872f8fd39f15901f217161b6f4860e4f152ed387ed7652e74f94406beeadfb7c3a1ef1b5310ff4f0346ca8795318385ad6792b26d66e869186a9b7aa76ef6f2736b45f1f2fdd11a9dff6cac0e9ef0f9212a13fcc7af93502301faac43994d75673aacd48868edb3065c462e78544d1886de41a804690d6c6e46e914ce0c7242089c9550146953c4c90498b08ac8c2940f57318f0dd63e89b9da6451b3f9a9f8fff67adbf75c421df9cdf321df949e4f41a7e8c9f316734eb4358874ca5ea6e2a460dcf68e16a6e1f549808ae45a62534c2d9452e48f98bc654bfca837196012c5337cce13c90560eb8b2c7bd91d6c4c52c70154924eef6c6023eb5102164ada1555c189dc9939592879109acbe16e3d81880768c32a036d4cd8003de596b7889b4027eba0af85446026044c15cd09b01a4a063d788f581ce48d5cbd350c1dc4235a22405f474ad0c11f5231b5ed7d8ee9be2439)
theorem lev3 : lev 18446798701602677395 4 162 (full 200 v4) (full 200 v4) v3 = true ∧ 1183 < (full 200 v3).length := by decide +kernel
def v2 : List Nat := eval% SearchProposal2752.level 9 1183 798 (full 200 v3) []
theorem lev2 : lev 18446798701602677395 9 1183 (full 200 v3) (full 200 v3) v2 = true ∧ 2319 < (full 200 v2).length := by decide +kernel
def v1 : List Nat := eval% SearchProposal2752.level 9 2319 1091 (full 200 v2) []
theorem lev1 : lev 18446798701602677395 9 2319 (full 200 v2) (full 200 v2) v1 = true ∧ 9667 < (full 200 v1).length := by decide +kernel
def J : Jn := ⟨7,9667,406732584240120397706884074318359686830,281814411383153,281814411383178,18446741872034725462,18446744073726369321,20440379996895298351,24402614889143500468⟩
theorem root : rtU 18446798701602677371 18446798701602677395 J (full 200 v1) (full 200 v1) = true := by decide +kernel
theorem fee : (J.R + 2^40+1)*10^10 ≤ pwL 18446798701602677371 16 34655 * 11938438556 := by decide +kernel
#print axioms lev4
#print axioms lev3
#print axioms lev2
#print axioms lev1
#print axioms root
#print axioms fee
end Uniform2754.U5
