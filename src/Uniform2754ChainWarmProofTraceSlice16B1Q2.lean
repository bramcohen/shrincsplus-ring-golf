import Uniform2754ChainWarmProofTraceFlat
import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B1Q2
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768

def family := init book16_1_0 book16_1_2
def v0 := eval% (WarmCore.Proposal.estimate 16 1 2 0 0)
def r0 : Row := fun _ => v0
theorem p0 : rowOK family 2 0 r0 = true := flatRow a16 b16 2 0 v0 (by decide +kernel)
def v1 := eval% (WarmCore.Proposal.estimate 16 1 2 1 0)
def r1 : Row := fun _ => v1
theorem p1 : rowOK family 2 1 r1 = true := flatRow a16 b16 2 1 v1 (by decide +kernel)
def v2 := eval% (WarmCore.Proposal.estimate 16 1 2 2 0)
def r2 : Row := fun _ => v2
theorem p2 : rowOK family 2 2 r2 = true := flatRow a16 b16 2 2 v2 (by decide +kernel)
def sheet : Sheet := (put 2 r2 (put 1 r1 (put 0 r0 (fun _ _ => 0))))
theorem bounds : layerOK (init book16_1_0 book16_1_2) 2 sheet := by
  unfold layerOK sheet
  exact (addOK p2 (addOK p1 (addOK p0 (nilOK _ _))))
#print axioms bounds
