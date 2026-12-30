import Uniform2754PairedHighMediumRun
import ShrinkHighWords2752
namespace Alias29.PairLite.Tape.P2Kernel.M.TrialMediumRun
def cache (g : Wide) (z : Nat) : Wide := fun f k =>
  if f<3 ∧ k<51 then read z f k else g f k
def g11 := compress (memo (fastFinish 50))
def z11 : Nat := eval% ShrinkHighWords2752.build 50 g11
def w11 := cache g11 z11
def stage10 := sharedBroad 16 10 50 (expand w11)
def z10 : Nat := eval% ShrinkHighWords2752.build 50 stage10
def w10 := cache stage10 z10
def stage9 := sharedBroad 16 9 50 (expand w10)
def z9 : Nat := eval% ShrinkHighWords2752.build 50 stage9
def w9 := cache stage9 z9
def stage8 := sharedBroad 16 8 50 (expand w9)
def z8 : Nat := eval% ShrinkHighWords2752.build 50 stage8
def w8 := cache stage8 z8
def stage7 := sharedBroad 16 7 50 (expand w8)
def z7 : Nat := eval% ShrinkHighWords2752.build 50 stage7
def w7 := cache stage7 z7
def stage6 := sharedBroad 16 6 50 (expand w7)
def z6 : Nat := eval% ShrinkHighWords2752.build 50 stage6
def w6 := cache stage6 z6
def stage5 := sharedBroad 16 5 50 (expand w6)
def z5 : Nat := eval% ShrinkHighWords2752.build 50 stage5
def w5 := cache stage5 z5
def stage4 := sharedBroad 16 4 50 (expand w5)
def z4 : Nat := eval% ShrinkHighWords2752.build 50 stage4
def w4 := cache stage4 z4
def stage3 := sharedBroad 16 3 50 (expand w4)
def z3 : Nat := eval% ShrinkHighWords2752.build 50 stage3
def w3 := cache stage3 z3
def stage2 := sharedBroad 16 2 50 (expand w3)
def z2 : Nat := eval% ShrinkHighWords2752.build 50 stage2
def w2 := cache stage2 z2
def stageU16 := sharedBroad 16 1 50 (expand w2)
def zU16 : Nat := eval% ShrinkHighWords2752.build 50 stageU16
def wU16 := cache stageU16 zU16
def stageU32 := sharedBroad 32 1 50 (expand w2)
def zU32 : Nat := eval% ShrinkHighWords2752.build 50 stageU32
def wU32 := cache stageU32 zU32
def stageU64 := sharedBroad 64 1 50 (expand w2)
def zU64 : Nat := eval% ShrinkHighWords2752.build 50 stageU64
def wU64 := cache stageU64 zU64
end Alias29.PairLite.Tape.P2Kernel.M.TrialMediumRun
namespace Alias29.PairLite.Tape.P2Kernel.M
theorem matchMediumRunWords :
    [TrialMediumRun.z11, TrialMediumRun.z10, TrialMediumRun.z9, TrialMediumRun.z8, TrialMediumRun.z7, TrialMediumRun.z6, TrialMediumRun.z5, TrialMediumRun.z4, TrialMediumRun.z3, TrialMediumRun.z2, TrialMediumRun.zU16, TrialMediumRun.zU32, TrialMediumRun.zU64] =
    [z11, z10, z9, z8, z7, z6, z5, z4, z3, z2, zU16, zU32, zU64] := rfl
#print axioms matchMediumRunWords
end Alias29.PairLite.Tape.P2Kernel.M
