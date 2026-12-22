import Uniform2754ChainOrderedProofNativeKeySet11
import Uniform2754ChainOrderedProofNativeCombinedQ11C1B8Columns
import Uniform2754ChainOrderedProofNativeAfterSheet
import Uniform2754ChainOrderedProofNativeHeadStore11
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ11T34BP
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := Contract.headSheet columns 4 8 1 16 Top11R1.X Top11R1.table
theorem checked (u : ℕ) : S = Census.selectedSheet 4 33 8 1 u 11 := by
  rw [S,Contract.headSheetEq columns 4 8 1 16 (by decide) Top11R1.ok Top11R1.tableOK,Contract.width 4 33 8 1 16 u 11 (by decide)]
def keptBatches : List (Frame (fineCheck S)) := fine11x8 S 4
def otherBatches : List (Frame (poolCheck S)) := pool11x8 S
def kept := concat keptBatches
def other := concat otherBatches
def row : Sparse.Index.TerminalRow 11 33 :=
  Sparse.Index.TerminalRow.ofBatches (S:=S) checked keptBatches otherBatches
#print axioms row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ11T34BP
