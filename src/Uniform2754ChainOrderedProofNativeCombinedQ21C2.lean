import Uniform2754ChainOrderedProofNativeKeySet21
import Uniform2754ChainOrderedProofNativeCombinedQ21C2Columns
import Uniform2754ChainOrderedProofNativeLines21
import Uniform2754ChainOrderedProofNativeRolling
import Uniform2754ChainOrderedProofNativeCombinedQ21C2B8
import Uniform2754ChainOrderedProofNativeCombinedQ21C2B9
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ21T43BP
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := Contract.rollSheet columns 3 10 2 16 Lines21.X Lines21.table
theorem checked (u : ℕ) : S = Census.selectedSheet 3 42 10 2 u 21 := by
  rw [S,Contract.rollSheetEq columns 3 10 2 16 (by decide) Lines21.ok Lines21.tableOK,Contract.width 3 42 10 2 16 u 21 (by decide)]
def keptBatches : List (Frame (fineCheck S)) := fine21x10 S 2
def otherBatches : List (Frame (poolCheck S)) := pool21x10 S
def kept := concat keptBatches
def other := concat otherBatches
def row : Sparse.Index.TerminalRow 21 42 :=
  Sparse.Index.TerminalRow.ofBatches (S:=S) checked keptBatches otherBatches
#print axioms row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ21T43BP
