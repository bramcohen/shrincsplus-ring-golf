import Uniform2754ChainOrderedProofNativeJointFourthSheet
import Uniform2754ChainOrderedProofNativeReuse
import Uniform2754ChainPrefixProofDeckB5N3Ready
import Uniform2754ChainFootprintUniversalCharge
import Uniform2754ChainOrderedProofNativePortableQ20P43Columns
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Portable.Q20P43
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def smallX := Rim.cut Block5N3.table 3 3
theorem smallXOk : smallX = Ending.sliced 3 :=
  Rim.valid (n:=3) Block5N3.checked (by decide) (by decide)
def S := Joint.priced Gather.Universal.Late.fourth smallX memoPool 3 10
def U := UniversalPages.cached memoPool 10
def F : List (Frame (fineCheck S)) := fourthFine20x10 S
def M : List (Frame (poolCheck U)) := fourthPool20x10 U
def page := Sparse.fromRows (concat F) (concat M)
theorem poolBound : ∀ x ∈ concat M, x.2.1+x.2.2.1 ≤ 20 := by decide +kernel
theorem price (u : ℕ) :
    Sparse.Checks page (Joint.target Gather.Universal.Late.fourth 3 20 43 u) :=
  Joint.frames (b:=10) (X:=smallX) memoPool u smallXOk rfl rfl F M
    (UniversalPages.selected_entries memoPool 3 10 u (by decide) (by decide) M poolBound)
#print axioms price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Portable.Q20P43
