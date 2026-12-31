import Uniform2754PairedHighBatch
import ShrinkHighWords2752
set_option debug.skipKernelTC false
namespace Alias29.PairLite.Tape.P2Kernel.M
def cache (g : Wide) (z : Nat) : Wide := fun f k =>
  if f<3 ∧ k<51 then read z f k else g f k
def g11 := compress (memo (fastFinish 50))
def z11 : Nat := ((P2.z11 >>> 16848) <<< 2496) + 0x2663adb5965c840344977776c8ff5d1948d5b261435d35f00003b439755b94e3fca5be63cf042fdd0c232ea7c501862444d00000000000000000000000000000000000000000000000000000000018009628e6ca0ef86515ea38011dc0289ed982c60a7d9d400001c01f26f55314712a601d825ef7bb5086b797ce465a4686f00000000000000000000000000000000000000000000000000000000008e74ed2825d90d558d8852875b2db089ba360f4479df920000058c3a4b005a936e484c20e0f5b548ca2bf2403269967d0d0000000000000000000000000000000000000000000000000000000000159a5d99d49bf46217ba8e6cf67a48258eba5b8c3cf35000000134bcf5ff53f19698db2f2219bafe5e41ad6dd68f21da630000000000000000000000000000000000000000000000000000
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
end Alias29.PairLite.Tape.P2Kernel.M
