import Uniform2754ChainOrderedProofNativeShell
import Uniform2754ChainOrderedProofNativeHeadRoll
import Uniform2754ChainOrderedProofNativeHeadBank24
import Uniform2754ChainOrderedProofNativeHeadStore23
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
open Contract
namespace Top24R0
def X := cache 0 Rates24c0.rows
def H := headAt X
theorem ok : X=Ending.sliced 0 := cacheEq 0 Rates24c0.rows
def prior : HeadBank H := prevBank Top23R0.bank (congrArg headAt (Top23R0.ok.trans ok.symm))
shellHeadCells 24
def table := rollBank bank
theorem tableOK : table=headAt X := rollBankEq bank
#print axioms tableOK
end Top24R0
namespace Top24R1
def X := cache 1 Rates24c1.rows
def H := headAt X
theorem ok : X=Ending.sliced 1 := cacheEq 1 Rates24c1.rows
def prior : HeadBank H := prevBank Top23R1.bank (congrArg headAt (Top23R1.ok.trans ok.symm))
shellHeadCells 24
def table := rollBank bank
theorem tableOK : table=headAt X := rollBankEq bank
#print axioms tableOK
end Top24R1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo
