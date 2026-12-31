import Uniform2754ChainWarmProofTraceFlat
import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice32B1Q1
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768

def family := init book32_1_0 book32_1_2
def v0 := eval% (WarmCore.Proposal.estimate 32 1 1 0 0)
def r0 : Row := fun _ => v0
theorem p0 : rowOK family 1 0 r0 = true := flatRow a32 b32 1 0 v0 (by decide +kernel)
def v1 := eval% (WarmCore.Proposal.estimate 32 1 1 1 0)
def r1 : Row := fun _ => v1
theorem p1 : rowOK family 1 1 r1 = true := flatRow a32 b32 1 1 v1 (by decide +kernel)
def sheet : Sheet := (put 1 r1 (put 0 r0 (fun _ _ => 0)))
theorem bounds : layerOK (init book32_1_0 book32_1_2) 1 sheet := by
  unfold layerOK sheet
  exact (addOK p1 (addOK p0 (nilOK _ _)))
#print axioms bounds
