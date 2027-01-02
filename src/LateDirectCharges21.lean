import LateDirectFrames21
import LateDirectReuseBills

namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared.N21
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

theorem pool8 : Pass (optCoarse q8 rates a8 8 21) 22 := .s1 22 (.s1 4 .first)
def keptRows8 := optBill (optEnds Span.terminalLevels 21 8 u8) rates a8 key indexMap 8 21
private abbrev P0 := Pass (keptRows8)
theorem kept8 : P0 811 := .s1 811 (.s1 800 (.s8 32 (.s16 32 .first)))
theorem pool9 : Pass (optCoarse q9 rates a9 9 21) 22 := .s1 22 (.s1 4 .first)
def keptRows9 := optBill (optEnds Span.terminalLevels 21 9 u9) rates a9 key indexMap 9 21
private abbrev P1 := Pass (keptRows9)
theorem kept9 : P1 811 := .s1 811 (.s1 800 (.s8 32 (.s16 32 .first)))
theorem pool10 : Pass (optCoarse q10 rates a10 10 21) 22 := .s1 22 (.s1 4 .first)
def keptRows10 := optBill (optEnds Span.terminalLevels 21 10 u10) rates a10 key indexMap 10 21
private abbrev P2 := Pass (keptRows10)
theorem kept10 : P2 811 := .s1 811 (.s1 800 (.s8 32 (.s16 32 .first)))
end Uniform2754.LateProduct.Fast.Bank.Run.Shared.N21
