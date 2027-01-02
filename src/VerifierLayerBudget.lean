import VerifierLoadedPath2752
import VerifierPathBudget2752
import VerifierLayerRank2752
import VerificationFixedHash

/-! Allocate the remaining verifier work by profile. Each interval
from draw entry to tree entry includes the leaf, but excludes all
path HASH calls. The last tree interval includes the top edge. -/
namespace Alias29.U2752.Verifier.LayerBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.CountScreen (newV layer)
open PathBudget (treeBlocks treeOrdinary)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

/-- One draw, the decoded sum, then one or two leaf calls. -/
def blocks (l : Fin 4) := 1 + newV l.val + VerifyPlan.candidate.leaf l

def writer (l : Fin 4) := 98 + 13*(l.val % 2) + 32 + 17 + 2

/-- The rank charge includes a HASH, so subtract its compression
cost. Allow 23 ordinary cycles per chain call for both kinds. -/
def ordinary (l : Fin 4) :=
  (LayerDraw.rankAllowance l - 130) + 181 + 4 + 51*(layer l.val).plain +
  23*newV l.val + 9*55 + writer l + 128

theorem prices : ∀ l : Fin 4,
    newV l.val = VerifyPlan.candidate.digits l ∧
    (blocks l,ordinary l) =
      [(437,23568),(399,21775),(437,23520),(399,21823)].getD l.val (0,0) := by
  decide +kernel

/-- After the plain prefix, the exact remaining sum can be used
for the nine absorbing digits. -/
theorem split (l : Fin 4) (n r : Nat) (sum : n+r = newV l.val) :
    let front := LayerDraw.rankAllowance l - 130 + 181 + 4 + 51*(layer l.val).plain + 21*n
    let rest := writer l + 9*55 + 23*r + 128
    1+n+(r+VerifyPlan.candidate.leaf l) = blocks l ∧ front+rest ≤ ordinary l := by
  unfold blocks ordinary
  dsimp only
  omega

def charges (k l : Fin 4) := blocks l + treeBlocks k l
def costs (k l : Fin 4) := ordinary l + treeOrdinary k l
def four (f : Fin 4 → Nat) := f 0 + (f 1 + (f 2 + f 3))

def total (k : Fin 4) := LoadedPath.maxOrdinary k + four (costs k)

theorem profiles : ∀ k : Fin 4,
    LoadedPath.blocks k + four (charges k) = 2257 ∧
    total k = 208613 + 3*(k.val%2 + k.val/2) ∧ total k ≤ 208619 := by
  decide +kernel

theorem limit : 208619 + ORACLE_QUERY_RISCV_CYCLES*2257 = 502029 ∧
    502029 ≤ size.signature * VERIFICATION_CYCLES_PER_BYTE := by decide +kernel

end Alias29.U2752.Verifier.LayerBudget
