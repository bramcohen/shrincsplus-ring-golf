import LateDirectFrames11
import LateDirectReuseBills

namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared.N11
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

theorem pool8_0 : Pass (optCoarse q8 rates a8 8 11) 4 := .add .first (by decide +kernel)
theorem pool8 : Pass (optCoarse q8 rates a8 8 11) 12 := .add pool8_0 (by decide +kernel)

def keptRows8 := optBill (optEnds Span.terminalLevels 11 8 u8) rates a8 key indexMap 8 11
private abbrev P0 := Pass (keptRows8)
theorem kept8_0 : P0 32 := .add .first (by decide +kernel)
theorem kept8_1 : P0 64 := .add kept8_0 (by decide +kernel)
theorem kept8_2 : P0 96 := .add kept8_1 (by decide +kernel)
theorem kept8_3 : P0 128 := .add kept8_2 (by decide +kernel)
theorem kept8_4 : P0 160 := .add kept8_3 (by decide +kernel)
theorem kept8_5 : P0 192 := .add kept8_4 (by decide +kernel)
theorem kept8_6 : P0 224 := .add kept8_5 (by decide +kernel)
theorem kept8_7 : P0 256 := .add kept8_6 (by decide +kernel)
theorem kept8_8 : P0 288 := .add kept8_7 (by decide +kernel)
theorem kept8_9 : P0 320 := .add kept8_8 (by decide +kernel)
theorem kept8_10 : P0 352 := .add kept8_9 (by decide +kernel)
theorem kept8_11 : P0 384 := .add kept8_10 (by decide +kernel)
theorem kept8_12 : P0 416 := .add kept8_11 (by decide +kernel)
theorem kept8_13 : P0 448 := .add kept8_12 (by decide +kernel)
theorem kept8_14 : P0 480 := .add kept8_13 (by decide +kernel)
theorem kept8_15 : P0 512 := .add kept8_14 (by decide +kernel)
theorem kept8_16 : P0 544 := .add kept8_15 (by decide +kernel)
theorem kept8 : P0 573 := .add kept8_16 (by decide +kernel)

theorem pool9_0 : Pass (optCoarse q9 rates a9 9 11) 4 := .add .first (by decide +kernel)
theorem pool9 : Pass (optCoarse q9 rates a9 9 11) 12 := .add pool9_0 (by decide +kernel)

def keptRows9 := optBill (optEnds Span.terminalLevels 11 9 u9) rates a9 key indexMap 9 11
private abbrev P1 := Pass (keptRows9)
theorem kept9_0 : P1 32 := .add .first (by decide +kernel)
theorem kept9_1 : P1 64 := .add kept9_0 (by decide +kernel)
theorem kept9_2 : P1 96 := .add kept9_1 (by decide +kernel)
theorem kept9_3 : P1 128 := .add kept9_2 (by decide +kernel)
theorem kept9_4 : P1 160 := .add kept9_3 (by decide +kernel)
theorem kept9_5 : P1 192 := .add kept9_4 (by decide +kernel)
theorem kept9_6 : P1 224 := .add kept9_5 (by decide +kernel)
theorem kept9_7 : P1 256 := .add kept9_6 (by decide +kernel)
theorem kept9_8 : P1 288 := .add kept9_7 (by decide +kernel)
theorem kept9_9 : P1 320 := .add kept9_8 (by decide +kernel)
theorem kept9_10 : P1 352 := .add kept9_9 (by decide +kernel)
theorem kept9_11 : P1 384 := .add kept9_10 (by decide +kernel)
theorem kept9_12 : P1 416 := .add kept9_11 (by decide +kernel)
theorem kept9_13 : P1 448 := .add kept9_12 (by decide +kernel)
theorem kept9_14 : P1 480 := .add kept9_13 (by decide +kernel)
theorem kept9_15 : P1 512 := .add kept9_14 (by decide +kernel)
theorem kept9_16 : P1 544 := .add kept9_15 (by decide +kernel)
theorem kept9 : P1 573 := .add kept9_16 (by decide +kernel)

theorem pool10_0 : Pass (optCoarse q10 rates a10 10 11) 4 := .add .first (by decide +kernel)
theorem pool10 : Pass (optCoarse q10 rates a10 10 11) 12 := .add pool10_0 (by decide +kernel)

def keptRows10 := optBill (optEnds Span.terminalLevels 11 10 u10) rates a10 key indexMap 10 11
private abbrev P2 := Pass (keptRows10)
theorem kept10_0 : P2 32 := .add .first (by decide +kernel)
theorem kept10_1 : P2 64 := .add kept10_0 (by decide +kernel)
theorem kept10_2 : P2 96 := .add kept10_1 (by decide +kernel)
theorem kept10_3 : P2 128 := .add kept10_2 (by decide +kernel)
theorem kept10_4 : P2 160 := .add kept10_3 (by decide +kernel)
theorem kept10_5 : P2 192 := .add kept10_4 (by decide +kernel)
theorem kept10_6 : P2 224 := .add kept10_5 (by decide +kernel)
theorem kept10_7 : P2 256 := .add kept10_6 (by decide +kernel)
theorem kept10_8 : P2 288 := .add kept10_7 (by decide +kernel)
theorem kept10_9 : P2 320 := .add kept10_8 (by decide +kernel)
theorem kept10_10 : P2 352 := .add kept10_9 (by decide +kernel)
theorem kept10_11 : P2 384 := .add kept10_10 (by decide +kernel)
theorem kept10_12 : P2 416 := .add kept10_11 (by decide +kernel)
theorem kept10_13 : P2 448 := .add kept10_12 (by decide +kernel)
theorem kept10_14 : P2 480 := .add kept10_13 (by decide +kernel)
theorem kept10_15 : P2 512 := .add kept10_14 (by decide +kernel)
theorem kept10_16 : P2 544 := .add kept10_15 (by decide +kernel)
theorem kept10 : P2 573 := .add kept10_16 (by decide +kernel)


end Uniform2754.LateProduct.Fast.Bank.Run.Shared.N11
