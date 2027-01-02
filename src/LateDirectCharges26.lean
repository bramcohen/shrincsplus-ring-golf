import LateDirectFrames26
import LateDirectReuseBills

namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared.N26
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

private abbrev P0 := Pass (optCoarse q8 rates a8 8 26)
theorem pool8 : P0 27 := .s1 27 (.s1 12 (.s1 4 .first))
def keptRows8 := optBill (optEnds Span.terminalLevels 26 8 u8) rates a8 key indexMap 8 26
private abbrev P1 := Pass (keptRows8)
theorem kept8 : P1 811 := .s1 811 (.s1 800 (.s8 32 (.s16 32 .first)))
private abbrev P2 := Pass (optCoarse q9 rates a9 9 26)
theorem pool9 : P2 27 := .s1 27 (.s1 12 (.s1 4 .first))
def keptRows9 := optBill (optEnds Span.terminalLevels 26 9 u9) rates a9 key indexMap 9 26
private abbrev P3 := Pass (keptRows9)
theorem kept9 : P3 811 := .s1 811 (.s1 800 (.s8 32 (.s16 32 .first)))
private abbrev P4 := Pass (optCoarse q10 rates a10 10 26)
theorem pool10 : P4 27 := .s1 27 (.s1 12 (.s1 4 .first))
def keptRows10 := optBill (optEnds Span.terminalLevels 26 10 u10) rates a10 key indexMap 10 26
private abbrev P5 := Pass (keptRows10)
theorem kept10 : P5 811 := .s1 811 (.s1 800 (.s8 32 (.s16 32 .first)))
end Uniform2754.LateProduct.Fast.Bank.Run.Shared.N26
