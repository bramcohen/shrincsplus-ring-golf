import Uniform2754PairedHighRun
import ShrinkHighWords2752
namespace Alias29.PairLite.Tape.P2Kernel.TrialRun
def w10 := cached g10 z10
def stage9 := sharedBroad 16 9 73 (expand w10)
def z9 : Nat := eval% ShrinkHighWords2752.build 73 stage9
def w9 := cached stage9 z9
def stage8 := sharedBroad 16 8 73 (expand w9)
def z8 : Nat := eval% ShrinkHighWords2752.build 73 stage8
def w8 := cached stage8 z8
def stage7 := sharedBroad 16 7 73 (expand w8)
def z7 : Nat := eval% ShrinkHighWords2752.build 73 stage7
def w7 := cached stage7 z7
def stage6 := sharedBroad 16 6 73 (expand w7)
def z6 : Nat := eval% ShrinkHighWords2752.build 73 stage6
def w6 := cached stage6 z6
def stage5 := sharedBroad 16 5 73 (expand w6)
def z5 : Nat := eval% ShrinkHighWords2752.build 73 stage5
def w5 := cached stage5 z5
def stage4 := sharedBroad 16 4 73 (expand w5)
def z4 : Nat := eval% ShrinkHighWords2752.build 73 stage4
def w4 := cached stage4 z4
def stage3 := sharedBroad 16 3 73 (expand w4)
def z3 : Nat := eval% ShrinkHighWords2752.build 73 stage3
def w3 := cached stage3 z3
def stage2 := sharedBroad 16 2 73 (expand w3)
def z2 : Nat := eval% ShrinkHighWords2752.build 73 stage2
def w2 := cached stage2 z2
def stageU16 := sharedBroad 16 1 73 (expand w2)
def zU16 : Nat := eval% ShrinkHighWords2752.build 73 stageU16
def wU16 := cached stageU16 zU16
def stageU32 := sharedBroad 32 1 73 (expand w2)
def zU32 : Nat := eval% ShrinkHighWords2752.build 73 stageU32
def wU32 := cached stageU32 zU32
def stageU64 := sharedBroad 64 1 73 (expand w2)
def zU64 : Nat := eval% ShrinkHighWords2752.build 73 stageU64
def wU64 := cached stageU64 zU64
end Alias29.PairLite.Tape.P2Kernel.TrialRun
namespace Alias29.PairLite.Tape.P2Kernel
theorem matchRunWords :
    [TrialRun.z9, TrialRun.z8, TrialRun.z7, TrialRun.z6, TrialRun.z5, TrialRun.z4, TrialRun.z3, TrialRun.z2, TrialRun.zU16, TrialRun.zU32, TrialRun.zU64] =
    [z9, z8, z7, z6, z5, z4, z3, z2, zU16, zU32, zU64] := rfl
#print axioms matchRunWords
end Alias29.PairLite.Tape.P2Kernel
