import VerifierLoadedPath2752
import VerifierPathBudget2752
import VerifierLayerRank2752
import VerificationFixedHash
namespace Alias29.U2752.Verifier.LayerBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.CountScreen (newV layer)
open PathBudget (treeBlocks treeOrdinary)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000
def blocks (l : Fin 4) := 1 + newV l.val + VerifyPlan.candidate.leaf l
def writer (l : Fin 4) := 98 + 13*(l.val % 2) + 32 + 17 + 2
def ordinary (l : Fin 4) :=
 (LayerDraw.rankAllowance l - 130) + 181 + 4 + 51*(layer l.val).plain +
 23*newV l.val + 9*55 + writer l + 128
def charges (k l : Fin 4) := blocks l + treeBlocks k l
def costs (k l : Fin 4) := ordinary l + treeOrdinary k l
def four (f : Fin 4 → Nat) := f 0 + (f 1 + (f 2 + f 3))
def total (k : Fin 4) := LoadedPath.maxOrdinary k + four (costs k)
theorem profiles : ∀ k : Fin 4,
  LoadedPath.blocks k + four (charges k) = 2257 ∧
  total k = 208613 + 3*(k.val%2 + k.val/2) ∧ total k ≤ 208619 := by
 decide +kernel
#print axioms profiles
end Alias29.U2752.Verifier.LayerBudget
