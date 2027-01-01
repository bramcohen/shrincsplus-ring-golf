import SearchDiffProposal2752
import ShrinkCostDiff2752
import Alias29SearchRows
namespace Alias29.SearchCost.T1
open Alias29.SearchCost
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 100000
def tips := List.replicate 10 S
def v1 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 0 9 63 tips tips []
theorem lev1 : lev 18446798701602677395 0 9 tips tips v1 = true ∧ 63 < (full 200 v1).length := by decide +kernel
def v2 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 4 63 72 (full 200 v1) (full 200 v1) (ShrinkCostDiff2752.read 80 0xcb8b498e8cb28cb7c7c2804b3f26ff5433e1dc89b4194a94355e4a311cc17106229c01d9137e7c3f9a9966c538483c9bb317057e2fdb32de7ef85b965d8f6994311296a8fbe6b9d3cee22bf428e4b1f2facbb52579667bbe22e23b171922cdfec66e2479cbf81ce8d1af21292e76afa640f5e509cfa3fd679451ceaa251bd0be1db57435d9545bcbcef524edfef1533ee6e09ad5e81743d2f0bea98531aa8b0eb09162dafc54a15f25e570ca6072a0f2e443bfc90c728d96524aba32a201db2dc2944d008356b3bae275e58f4cee12a9902b58796068bde9fd7fbad7793161a69e927805839ab59e47c36137bb0f5e1778adbe1e8dc611a9441155058bbd1901ce9687084b38d22c22503f0ee70ca8b3eaa73f7d9cf37726f6e67b49c81c2e5e4147a70796a8ed1a41d22152a4886e6a55a903efd9da60002c6e96566a9a4238f26793cdc1e1ff04dffcfb9074a2971654cd60115a0eb9aab702330241c971208224db9616a413cb0f4e4cc28571bfd2f9f0d10c01d21add5303743610820af0c838788631f33)
theorem lev2 : lev 18446798701602677395 4 63 (full 200 v1) (full 200 v1) v2 = true ∧ 72 < (full 200 v2).length := by decide +kernel
def v3 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 4 72 116 (full 200 v2) (full 200 v2) (ShrinkCostDiff2752.read 80 0x23d57d756f646be61a68e668be99776694b5d644693859c2d16a16239d626b48ce23cdecda2fc1cad45c760650d6e0f619ab4de311e17463e6ad68c4f4eb40561813ee1eb19d42f350d69f19f6346d05a7a87bc2c1edc6bf653cef03613976683931002a94bf38e5d90966ac8f8a6329e6609256722b382d79f50f5344e73f3687a6789ed04bd6a08345a76c460b7403f706535cb67bc2a2e494de1b7ceac45f1ea94401baa73dc06df9c7a6d6f913f1dbf0901610f06575583ffa69ffea9f7ddeb0f8b83f9ace450e4ffcad98620d4c308a613dab139a92e1e0c894c942d3f2bbd6d8056cf62f7663db49bc06ab70d7d30aee25f6e3e09188caa623e8c68222cda892ed015bb0135ccc4ba3d76b064d7df78da604f0953f90803e400a8b28d2cbe9c93ee4f56a597bfa46a2ae9dae8415abf912c8073aca9d3658ef2e09e37eb242eec5134567b0d23f82fae721786ab1c9ab14e2a17b16aab699ee84bcf6cbbe1a8bd4bc3e2f04e21e5829b9f318b50b5cadb901d9bf249b88afd5073ddf165680b0639d483efc063689cf5fd9a054d3430cabc10328884d4bdb983a1cac0c157943480536c21d6b260c31fa11bf9bc0ac68b6b10b35)
theorem lev3 : lev 18446798701602677395 4 72 (full 200 v2) (full 200 v2) v3 = true ∧ 116 < (full 200 v3).length := by decide +kernel
def v4 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 5 116 206 (full 200 v3) (full 200 v3) []
theorem lev4 : lev 18446798701602677395 5 116 (full 200 v3) (full 200 v3) v4 = true ∧ 206 < (full 200 v4).length := by decide +kernel
def v5 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 6 206 407 (full 200 v4) (full 200 v4) []
theorem lev5 : lev 18446798701602677395 6 206 (full 200 v4) (full 200 v4) v5 = true ∧ 413 < (full 200 v5).length := by decide +kernel
def v6 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 7 413 615 (full 200 v5) (full 200 v5) []
theorem lev6 : lev 18446798701602677395 7 413 (full 200 v5) (full 200 v5) v6 = true ∧ 990 < (full 200 v6).length := by decide +kernel
def v7 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 9 990 710 (full 200 v6) (full 200 v6) []
theorem lev7 : lev 18446798701602677395 9 990 (full 200 v6) (full 200 v6) v7 = true ∧ 1534 < (full 200 v7).length := by decide +kernel
def v8 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 8 1534 1060 (full 200 v7) (full 200 v7) []
theorem lev8 : lev 18446798701602677395 8 1534 (full 200 v7) (full 200 v7) v8 = true ∧ 8298 < (full 200 v8).length := by decide +kernel
def v9 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 0 9 72 tips tips []
theorem lev9 : lev 18446798701602677395 0 9 tips tips v9 = true ∧ 72 < (full 200 v9).length := by decide +kernel
def v10 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 4 72 116 (full 200 v9) (full 200 v9) (ShrinkCostDiff2752.read 80 0x1c6fb6ed56b9302414ab4ec0ac408e3b4f7e242e20d43dde82d67e1788b3c0bf1ec45673c5c6530c99a33f9acb38542922e7fcef9c1cd5433e1dc87b4194a9435de4a311cc17106229c01d9137e7c3f9a9966c538483c9bb317057e2fdb32de7ef85b965d8f6994311297a8fbe6b9d34ee22bf428e4b1f2facb952579667bbe62e23b171922cdfec66e6479cbf81c68d1af21296e76afa640f5e509cfa3fd679451ceea251bd0be1d357435d9549bcbcef524cdfef1533eeee09ad5e81743d2f0bea98531aa8b0eb09162dafcd4a15f25e56fca6072a0f36443bfc90c328d96524ada32a201db1dc2944d008756b3bae277e58f4cee10a9902b587960e8bde9fd7fbad7793161a69e927805859ab59e47c26137bb0f5e3778adbe1e8dc611a9441155058bbd1902ce9687084af8d22c22502f0ee70ca8b7eaa73f7d9df37726f6e5fb49c81c2e6e4147a70796a8ed1a41d221d2a4886e6a45a903efd9dae0002c6e96566a9a4238f26793cdc1e1ff04dffcfb9074a2971654d560115a0eb9aab302330241c971a08224db96169413cb0f4e4cc48571bfd2f9f0910c01d21add5703745521db57f0c83c5ab15b933)
theorem lev10 : lev 18446798701602677395 4 72 (full 200 v9) (full 200 v9) v10 = true ∧ 116 < (full 200 v10).length := by decide +kernel
def v11 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 5 116 206 (full 200 v10) (full 200 v10) []
theorem lev11 : lev 18446798701602677395 5 116 (full 200 v10) (full 200 v10) v11 = true ∧ 206 < (full 200 v11).length := by decide +kernel
def v12 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 6 206 407 (full 200 v11) (full 200 v11) []
theorem lev12 : lev 18446798701602677395 6 206 (full 200 v11) (full 200 v11) v12 = true ∧ 413 < (full 200 v12).length := by decide +kernel
def v13 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 7 413 615 (full 200 v5) (full 200 v12) []
theorem lev13 : lev 18446798701602677395 7 413 (full 200 v5) (full 200 v12) v13 = true ∧ 990 < (full 200 v13).length := by decide +kernel
def v14 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 9 990 710 (full 200 v6) (full 200 v13) []
theorem lev14 : lev 18446798701602677395 9 990 (full 200 v6) (full 200 v13) v14 = true ∧ 1534 < (full 200 v14).length := by decide +kernel
def v15 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 8 1534 1060 (full 200 v7) (full 200 v14) []
theorem lev15 : lev 18446798701602677395 8 1534 (full 200 v7) (full 200 v14) v15 = true ∧ 8298 < (full 200 v15).length := by decide +kernel
def J : Jn := ⟨6,8298,406732584240120397706884074318359686830,281814411383153,281814411383178,18446739670360424861,18446744073743187025,20605052599834587222,24599208206534403669⟩
theorem root : rtU 18446798701602677371 18446798701602677395 J (full 200 v8) (full 200 v15) = true := by decide +kernel
theorem fee : (24599208206534403669+1099511627777)*10^10 ≤ pwL 18446798701602677371 16 37364 * 11938438556 := by decide +kernel
#print axioms lev1
#print axioms lev2
#print axioms lev3
#print axioms lev4
#print axioms lev5
#print axioms lev6
#print axioms lev7
#print axioms lev8
#print axioms lev9
#print axioms lev10
#print axioms lev11
#print axioms lev12
#print axioms lev13
#print axioms lev14
#print axioms lev15
#print axioms root
#print axioms fee
end Alias29.SearchCost.T1
