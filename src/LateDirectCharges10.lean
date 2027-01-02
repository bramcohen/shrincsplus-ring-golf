import LateDirectFrames10
import LateDirectReuseBills

namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared.N10
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

theorem pool8 : Pass (optCoarse q8 rates a8 8 10) 11 := .s1 11 (.s1 4 .first)
def keptRows8 := optBill (optEnds Span.terminalLevels 10 8 u8) rates a8 key indexMap 8 10
private abbrev P0 := Pass (keptRows8)
theorem kept8 : P0 426 := .s1 426 (.s1 416 (.s4 32 (.s8 32 .first)))
theorem pool9 : Pass (optCoarse q9 rates a9 9 10) 11 := .s1 11 (.s1 4 .first)
def keptRows9 := optBill (optEnds Span.terminalLevels 10 9 u9) rates a9 key indexMap 9 10
private abbrev P1 := Pass (keptRows9)
theorem kept9 : P1 426 := .s1 426 (.s1 416 (.s4 32 (.s8 32 .first)))
theorem pool10 : Pass (optCoarse q10 rates a10 10 10) 11 := .s1 11 (.s1 4 .first)
def keptRows10 := optBill (optEnds Span.terminalLevels 10 10 u10) rates a10 key indexMap 10 10
private abbrev P2 := Pass (keptRows10)
theorem kept10 : P2 426 := .s1 426 (.s1 416 (.s4 32 (.s8 32 .first)))
end Uniform2754.LateProduct.Fast.Bank.Run.Shared.N10
