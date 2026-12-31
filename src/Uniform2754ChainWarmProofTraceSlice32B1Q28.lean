import Uniform2754ChainWarmProofTraceFlat
import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice32B1Q28
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768

def family := init book32_1_0 book32_1_2
def v0 := eval% (WarmCore.Proposal.estimate 32 1 28 0 0)
def r0 : Row := fun _ => v0
theorem p0 : rowOK family 28 0 r0 = true := flatRow a32 b32 28 0 v0 (by decide +kernel)
def v1 := eval% (WarmCore.Proposal.estimate 32 1 28 1 0)
def r1 : Row := fun _ => v1
theorem p1 : rowOK family 28 1 r1 = true := flatRow a32 b32 28 1 v1 (by decide +kernel)
def v2 := eval% (WarmCore.Proposal.estimate 32 1 28 2 0)
def r2 : Row := fun _ => v2
theorem p2 : rowOK family 28 2 r2 = true := flatRow a32 b32 28 2 v2 (by decide +kernel)
def v3 := eval% (WarmCore.Proposal.estimate 32 1 28 3 0)
def r3 : Row := fun _ => v3
theorem p3 : rowOK family 28 3 r3 = true := flatRow a32 b32 28 3 v3 (by decide +kernel)
def v4 := eval% (WarmCore.Proposal.estimate 32 1 28 4 0)
def r4 : Row := fun _ => v4
theorem p4 : rowOK family 28 4 r4 = true := flatRow a32 b32 28 4 v4 (by decide +kernel)
def v5 := eval% (WarmCore.Proposal.estimate 32 1 28 5 0)
def r5 : Row := fun _ => v5
theorem p5 : rowOK family 28 5 r5 = true := flatRow a32 b32 28 5 v5 (by decide +kernel)
def v6 := eval% (WarmCore.Proposal.estimate 32 1 28 6 0)
def r6 : Row := fun _ => v6
theorem p6 : rowOK family 28 6 r6 = true := flatRow a32 b32 28 6 v6 (by decide +kernel)
def v7 := eval% (WarmCore.Proposal.estimate 32 1 28 7 0)
def r7 : Row := fun _ => v7
theorem p7 : rowOK family 28 7 r7 = true := flatRow a32 b32 28 7 v7 (by decide +kernel)
def v8 := eval% (WarmCore.Proposal.estimate 32 1 28 8 0)
def r8 : Row := fun _ => v8
theorem p8 : rowOK family 28 8 r8 = true := flatRow a32 b32 28 8 v8 (by decide +kernel)
def v9 := eval% (WarmCore.Proposal.estimate 32 1 28 9 0)
def r9 : Row := fun _ => v9
theorem p9 : rowOK family 28 9 r9 = true := flatRow a32 b32 28 9 v9 (by decide +kernel)
def v10 := eval% (WarmCore.Proposal.estimate 32 1 28 10 0)
def r10 : Row := fun _ => v10
theorem p10 : rowOK family 28 10 r10 = true := flatRow a32 b32 28 10 v10 (by decide +kernel)
def v11 := eval% (WarmCore.Proposal.estimate 32 1 28 11 0)
def r11 : Row := fun _ => v11
theorem p11 : rowOK family 28 11 r11 = true := flatRow a32 b32 28 11 v11 (by decide +kernel)
def v12 := eval% (WarmCore.Proposal.estimate 32 1 28 12 0)
def r12 : Row := fun _ => v12
theorem p12 : rowOK family 28 12 r12 = true := flatRow a32 b32 28 12 v12 (by decide +kernel)
def v13 := eval% (WarmCore.Proposal.estimate 32 1 28 13 0)
def r13 : Row := fun _ => v13
theorem p13 : rowOK family 28 13 r13 = true := flatRow a32 b32 28 13 v13 (by decide +kernel)
def v14 := eval% (WarmCore.Proposal.estimate 32 1 28 14 0)
def r14 : Row := fun _ => v14
theorem p14 : rowOK family 28 14 r14 = true := flatRow a32 b32 28 14 v14 (by decide +kernel)
def v15 := eval% (WarmCore.Proposal.estimate 32 1 28 15 0)
def r15 : Row := fun _ => v15
theorem p15 : rowOK family 28 15 r15 = true := flatRow a32 b32 28 15 v15 (by decide +kernel)
def v16 := eval% (WarmCore.Proposal.estimate 32 1 28 16 0)
def r16 : Row := fun _ => v16
theorem p16 : rowOK family 28 16 r16 = true := flatRow a32 b32 28 16 v16 (by decide +kernel)
def v17 := eval% (WarmCore.Proposal.estimate 32 1 28 17 0)
def r17 : Row := fun _ => v17
theorem p17 : rowOK family 28 17 r17 = true := flatRow a32 b32 28 17 v17 (by decide +kernel)
def v18 := eval% (WarmCore.Proposal.estimate 32 1 28 18 0)
def r18 : Row := fun _ => v18
theorem p18 : rowOK family 28 18 r18 = true := flatRow a32 b32 28 18 v18 (by decide +kernel)
def v19 := eval% (WarmCore.Proposal.estimate 32 1 28 19 0)
def r19 : Row := fun _ => v19
theorem p19 : rowOK family 28 19 r19 = true := flatRow a32 b32 28 19 v19 (by decide +kernel)
def v20 := eval% (WarmCore.Proposal.estimate 32 1 28 20 0)
def r20 : Row := fun _ => v20
theorem p20 : rowOK family 28 20 r20 = true := flatRow a32 b32 28 20 v20 (by decide +kernel)
def v21 := eval% (WarmCore.Proposal.estimate 32 1 28 21 0)
def r21 : Row := fun _ => v21
theorem p21 : rowOK family 28 21 r21 = true := flatRow a32 b32 28 21 v21 (by decide +kernel)
def v22 := eval% (WarmCore.Proposal.estimate 32 1 28 22 0)
def r22 : Row := fun _ => v22
theorem p22 : rowOK family 28 22 r22 = true := flatRow a32 b32 28 22 v22 (by decide +kernel)
def v23 := eval% (WarmCore.Proposal.estimate 32 1 28 23 0)
def r23 : Row := fun _ => v23
theorem p23 : rowOK family 28 23 r23 = true := flatRow a32 b32 28 23 v23 (by decide +kernel)
def v24 := eval% (WarmCore.Proposal.estimate 32 1 28 24 0)
def r24 : Row := fun _ => v24
theorem p24 : rowOK family 28 24 r24 = true := flatRow a32 b32 28 24 v24 (by decide +kernel)
def v25 := eval% (WarmCore.Proposal.estimate 32 1 28 25 0)
def r25 : Row := fun _ => v25
theorem p25 : rowOK family 28 25 r25 = true := flatRow a32 b32 28 25 v25 (by decide +kernel)
def v26 := eval% (WarmCore.Proposal.estimate 32 1 28 26 0)
def r26 : Row := fun _ => v26
theorem p26 : rowOK family 28 26 r26 = true := flatRow a32 b32 28 26 v26 (by decide +kernel)
def v27 := eval% (WarmCore.Proposal.estimate 32 1 28 27 0)
def r27 : Row := fun _ => v27
theorem p27 : rowOK family 28 27 r27 = true := flatRow a32 b32 28 27 v27 (by decide +kernel)
def v28 := eval% (WarmCore.Proposal.estimate 32 1 28 28 0)
def r28 : Row := fun _ => v28
theorem p28 : rowOK family 28 28 r28 = true := flatRow a32 b32 28 28 v28 (by decide +kernel)
def sheet : Sheet := (put 28 r28 (put 27 r27 (put 26 r26 (put 25 r25 (put 24 r24 (put 23 r23 (put 22 r22 (put 21 r21 (put 20 r20 (put 19 r19 (put 18 r18 (put 17 r17 (put 16 r16 (put 15 r15 (put 14 r14 (put 13 r13 (put 12 r12 (put 11 r11 (put 10 r10 (put 9 r9 (put 8 r8 (put 7 r7 (put 6 r6 (put 5 r5 (put 4 r4 (put 3 r3 (put 2 r2 (put 1 r1 (put 0 r0 (fun _ _ => 0))))))))))))))))))))))))))))))
theorem bounds : layerOK (init book32_1_0 book32_1_2) 28 sheet := by
  unfold layerOK sheet
  exact (addOK p28 (addOK p27 (addOK p26 (addOK p25 (addOK p24 (addOK p23 (addOK p22 (addOK p21 (addOK p20 (addOK p19 (addOK p18 (addOK p17 (addOK p16 (addOK p15 (addOK p14 (addOK p13 (addOK p12 (addOK p11 (addOK p10 (addOK p9 (addOK p8 (addOK p7 (addOK p6 (addOK p5 (addOK p4 (addOK p3 (addOK p2 (addOK p1 (addOK p0 (nilOK _ _))))))))))))))))))))))))))))))
#print axioms bounds
