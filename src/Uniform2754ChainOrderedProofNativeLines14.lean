import Uniform2754ChainOrderedProofNativeShell
import Uniform2754ChainOrderedProofNativePackedBook
import Uniform2754ChainOrderedProofNativeBankD14
import Uniform2754ChainOrderedProofNativeLines13
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Lines14
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
open Contract
def X := cache 2 ThirdBank14.rows
def G := Contract.sheet X
theorem ok : X=Ending.sliced 2 := cacheEq 2 ThirdBank14.rows
def prolong {H Y : Grid} (B : Stored H) (h : H=Y) : Stored Y where
  get k i d o j := ⟨(B.get k i d o j).value, by rw [(B.get k i d o j).checked,h]⟩
def prior : Stored G := prolong Lines13.bank (congrArg Contract.sheet (Lines13.ok.trans ok.symm))
shellThirdCells 14
def table := stored bank
theorem tableOK : table=Contract.sheet X := storedEq bank
#print axioms tableOK
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Lines14
