import Uniform2754ChainOrderedProofNativeShell
import Uniform2754ChainOrderedProofNativeHeadRoll
import Uniform2754ChainOrderedProofNativeHeadBank16
import Uniform2754ChainOrderedProofNativeHeadStore15
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
open Contract
namespace Top16R0
def X := cache 0 Rates16c0.rows
def H := headAt X
theorem ok : X=Ending.sliced 0 := cacheEq 0 Rates16c0.rows
def prior : HeadBank H := prevBank Top15R0.bank (congrArg headAt (Top15R0.ok.trans ok.symm))
shellHeadCells 16
def table := rollBank bank
theorem tableOK : table=headAt X := rollBankEq bank
#print axioms tableOK
end Top16R0
namespace Top16R1
def X := cache 1 Rates16c1.rows
def H := headAt X
theorem ok : X=Ending.sliced 1 := cacheEq 1 Rates16c1.rows
def prior : HeadBank H := prevBank Top15R1.bank (congrArg headAt (Top15R1.ok.trans ok.symm))
shellHeadCells 16
def table := rollBank bank
theorem tableOK : table=headAt X := rollBankEq bank
#print axioms tableOK
end Top16R1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo
