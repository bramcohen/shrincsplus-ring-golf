import Uniform2754ChainOrderedProofNativeKeySet21
import Uniform2754ChainOrderedProofNativeCombinedQ21C1Columns
import Uniform2754ChainOrderedProofNativeAfterSheet
import Uniform2754ChainOrderedProofNativeHeadStore21
import Uniform2754ChainOrderedProofNativeCombinedQ21C1B8
import Uniform2754ChainOrderedProofNativeCombinedQ21C1B9
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ21T42BP
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def S := Contract.headSheet columns 3 10 1 16 Top21R1.X Top21R1.table
theorem checked (u : ℕ) : S = Census.selectedSheet 3 41 10 1 u 21 := by
  rw [S,Contract.headSheetEq columns 3 10 1 16 (by decide) Top21R1.ok Top21R1.tableOK,Contract.width 3 41 10 1 16 u 21 (by decide)]
def keptBatches : List (Frame (fineCheck S)) := fine21x10 S 2
def otherBatches : List (Frame (poolCheck S)) := pool21x10 S
def kept := concat keptBatches
def other := concat otherBatches
def row : Sparse.Index.TerminalRow 21 41 :=
  Sparse.Index.TerminalRow.ofBatches (S:=S) checked keptBatches otherBatches
#print axioms row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.FramesQ21T42BP
