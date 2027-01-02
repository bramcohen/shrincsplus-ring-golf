import SearchDiffProposal2752
import ShrinkCostDiff2752
import Alias29SearchRows
namespace Alias29.SearchCost.T5
open Alias29.SearchCost
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 100000
def tips := List.replicate 423 S
def v1 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 7 422 157 tips tips []
theorem lev1 : lev 18446798701602677395 7 422 tips tips v1 = true ∧ 157 < (full 200 v1).length := by decide +kernel
def v2 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 4 157 636 (full 200 v1) (full 200 v1) (ShrinkCostDiff2752.read 80 0x1fdbd3ca01b02670a5a0f8b9f132c6fc3d5690e2b660e7e24caf350eaf5c9d999e1d6fa2d1156bb721d4d0d0a4f75d6c1765b8c5754b4a21087b33f135018dcb9371b9fef31b5bc96f87bab5ff87c729a22b18a9ced017e858e9307a12f7f6bfdfea9dfbda6141303e80ef55f5ef6704490a2fd894e153dff7c12ee24f5305c315a385c2fd8b1a49b16e286d9e8c749517b33f28f9b78299cbf93bc210f3c877ff710d1242670822aaa5a43812d1adb186b50bed7af5dc469bb6ac71a33f118834626dcaa2591319f55aff440f3dc5a8174ad553a2f5a1d60d7875c9c6e46fef5b70da761103ca768cc632f11565d922414b8daf374e51569368954016950ab56e322c2d335acfb6519fd6174138e11d663e463a81b6e2da603ebd73e022b4bb17da29329fbf84b7ae4ed1b58912853569174d05a8dcac6aa84635ce4cd6b1a97434b2cab24b968fd6cba05c519cbd8b787629ce14977e1113ab5330e377116f53e38cf0d34d8c9270afa136d39fefed3de19f4403c45395e36dce59bf01ebb8adc29dd6ea7052dc57009c2db7ecc9a602c64f2f1b9398131e813c1ba5a05cc9b40e45b5835dad76ab073a1a22e7011b884d04e36d713ee238d44110bc319336)
theorem lev2 : lev 18446798701602677395 4 157 (full 200 v1) (full 200 v1) v2 = true ∧ 1096 < (full 200 v2).length := by decide +kernel
def v3 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 9 1096 763 (full 200 v2) (full 200 v2) []
theorem lev3 : lev 18446798701602677395 9 1096 (full 200 v2) (full 200 v2) v3 = true ∧ 1965 < (full 200 v3).length := by decide +kernel
def v4 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 9 1965 1020 (full 200 v3) (full 200 v3) []
theorem lev4 : lev 18446798701602677395 9 1965 (full 200 v3) (full 200 v3) v4 = true ∧ 6839 < (full 200 v4).length := by decide +kernel
def J : Jn := ⟨6,6839,406732584240120397706884074318359686830,281814411383153,281814411383178,18446739670360424861,18446744073743187025,19511588637078010458,23293783357174536147⟩
theorem root : rtU 18446798701602677371 18446798701602677395 J (full 200 v4) (full 200 v4) = true := by decide +kernel
theorem fee : (23293783357174536147+1099511627777)*10^10 ≤ pwL 18446798701602677371 16 18951 * 11938438556 := by decide +kernel
#print axioms lev1
#print axioms lev2
#print axioms lev3
#print axioms lev4
#print axioms root
#print axioms fee
end Alias29.SearchCost.T5
