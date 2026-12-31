import Uniform2754ChainWarmProofTraceFlat
import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice32B1Q11
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768

def family := init book32_1_0 book32_1_2
def v0 := eval% (WarmCore.Proposal.estimate 32 1 11 0 0)
def r0 : Row := fun _ => v0
theorem p0 : rowOK family 11 0 r0 = true := flatRow a32 b32 11 0 v0 (by decide +kernel)
def v1 := eval% (WarmCore.Proposal.estimate 32 1 11 1 0)
def r1 : Row := fun _ => v1
theorem p1 : rowOK family 11 1 r1 = true := flatRow a32 b32 11 1 v1 (by decide +kernel)
def v2 := eval% (WarmCore.Proposal.estimate 32 1 11 2 0)
def r2 : Row := fun _ => v2
theorem p2 : rowOK family 11 2 r2 = true := flatRow a32 b32 11 2 v2 (by decide +kernel)
def v3 := eval% (WarmCore.Proposal.estimate 32 1 11 3 0)
def r3 : Row := fun _ => v3
theorem p3 : rowOK family 11 3 r3 = true := flatRow a32 b32 11 3 v3 (by decide +kernel)
def v4 := eval% (WarmCore.Proposal.estimate 32 1 11 4 0)
def r4 : Row := fun _ => v4
theorem p4 : rowOK family 11 4 r4 = true := flatRow a32 b32 11 4 v4 (by decide +kernel)
def v5 := eval% (WarmCore.Proposal.estimate 32 1 11 5 0)
def r5 : Row := fun _ => v5
theorem p5 : rowOK family 11 5 r5 = true := flatRow a32 b32 11 5 v5 (by decide +kernel)
def v6 := eval% (WarmCore.Proposal.estimate 32 1 11 6 0)
def r6 : Row := fun _ => v6
theorem p6 : rowOK family 11 6 r6 = true := flatRow a32 b32 11 6 v6 (by decide +kernel)
def v7 := eval% (WarmCore.Proposal.estimate 32 1 11 7 0)
def r7 : Row := fun _ => v7
theorem p7 : rowOK family 11 7 r7 = true := flatRow a32 b32 11 7 v7 (by decide +kernel)
def v8 := eval% (WarmCore.Proposal.estimate 32 1 11 8 0)
def r8 : Row := fun _ => v8
theorem p8 : rowOK family 11 8 r8 = true := flatRow a32 b32 11 8 v8 (by decide +kernel)
def v9 := eval% (WarmCore.Proposal.estimate 32 1 11 9 0)
def r9 : Row := fun _ => v9
theorem p9 : rowOK family 11 9 r9 = true := flatRow a32 b32 11 9 v9 (by decide +kernel)
def v10 := eval% (WarmCore.Proposal.estimate 32 1 11 10 0)
def r10 : Row := fun _ => v10
theorem p10 : rowOK family 11 10 r10 = true := flatRow a32 b32 11 10 v10 (by decide +kernel)
def v11 := eval% (WarmCore.Proposal.estimate 32 1 11 11 0)
def r11 : Row := fun _ => v11
theorem p11 : rowOK family 11 11 r11 = true := flatRow a32 b32 11 11 v11 (by decide +kernel)
def sheet : Sheet := (put 11 r11 (put 10 r10 (put 9 r9 (put 8 r8 (put 7 r7 (put 6 r6 (put 5 r5 (put 4 r4 (put 3 r3 (put 2 r2 (put 1 r1 (put 0 r0 (fun _ _ => 0)))))))))))))
theorem bounds : layerOK (init book32_1_0 book32_1_2) 11 sheet := by
  unfold layerOK sheet
  exact (addOK p11 (addOK p10 (addOK p9 (addOK p8 (addOK p7 (addOK p6 (addOK p5 (addOK p4 (addOK p3 (addOK p2 (addOK p1 (addOK p0 (nilOK _ _)))))))))))))
#print axioms bounds
