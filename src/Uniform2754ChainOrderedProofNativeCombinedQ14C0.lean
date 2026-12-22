import Uniform2754ChainOrderedProofNativeKeySet14
import Uniform2754ChainOrderedProofNativeCombinedQ14C0Columns
import Uniform2754ChainOrderedProofNativeAfterSheet
import Uniform2754ChainOrderedProofNativeHeadStore14
import Uniform2754ChainOrderedProofNativeCombinedQ14C0B8
import Uniform2754ChainOrderedProofNativeCombinedQ14C0B9
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ14T41BP
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := Contract.headSheet columns 4 10 0 16 Top14R0.X Top14R0.table
theorem checked (u : ℕ) : S = Census.selectedSheet 4 40 10 0 u 14 := by
  rw [S,Contract.headSheetEq columns 4 10 0 16 (by decide) Top14R0.ok Top14R0.tableOK,Contract.width 4 40 10 0 16 u 14 (by decide)]
def keptBatches : List (Frame (fineCheck S)) := fine14x10 S 4
def otherBatches : List (Frame (poolCheck S)) := pool14x10 S
def kept := concat keptBatches
def other := concat otherBatches
def row : Sparse.Index.TerminalRow 14 40 :=
  Sparse.Index.TerminalRow.ofBatches (S:=S) checked keptBatches otherBatches
#print axioms row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ14T41BP
