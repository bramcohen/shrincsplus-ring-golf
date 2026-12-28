import LateDirectFrames7
import LateDirectReuseBills

namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared.N7
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

theorem pool8_0 : Pass (optCoarse q8 rates a8 8 7) 4 := .add .first (by decide +kernel)
theorem pool8 : Pass (optCoarse q8 rates a8 8 7) 8 := .add pool8_0 (by decide +kernel)

def keptRows8 := optBill (optEnds Span.terminalLevels 7 8 u8) rates a8 key indexMap 8 7
theorem kept8_0 : Pass (keptRows8) 16 := .add .first (by decide +kernel)
theorem kept8_1 : Pass (keptRows8) 32 := .add kept8_0 (by decide +kernel)
theorem kept8_2 : Pass (keptRows8) 48 := .add kept8_1 (by decide +kernel)
theorem kept8_3 : Pass (keptRows8) 64 := .add kept8_2 (by decide +kernel)
theorem kept8_4 : Pass (keptRows8) 80 := .add kept8_3 (by decide +kernel)
theorem kept8_5 : Pass (keptRows8) 96 := .add kept8_4 (by decide +kernel)
theorem kept8_6 : Pass (keptRows8) 112 := .add kept8_5 (by decide +kernel)
theorem kept8_7 : Pass (keptRows8) 128 := .add kept8_6 (by decide +kernel)
theorem kept8_8 : Pass (keptRows8) 144 := .add kept8_7 (by decide +kernel)
theorem kept8_9 : Pass (keptRows8) 160 := .add kept8_8 (by decide +kernel)
theorem kept8_10 : Pass (keptRows8) 176 := .add kept8_9 (by decide +kernel)
theorem kept8_11 : Pass (keptRows8) 192 := .add kept8_10 (by decide +kernel)
theorem kept8_12 : Pass (keptRows8) 208 := .add kept8_11 (by decide +kernel)
theorem kept8_13 : Pass (keptRows8) 224 := .add kept8_12 (by decide +kernel)
theorem kept8_14 : Pass (keptRows8) 240 := .add kept8_13 (by decide +kernel)
theorem kept8_15 : Pass (keptRows8) 256 := .add kept8_14 (by decide +kernel)
theorem kept8_16 : Pass (keptRows8) 272 := .add kept8_15 (by decide +kernel)
theorem kept8_17 : Pass (keptRows8) 288 := .add kept8_16 (by decide +kernel)
theorem kept8_18 : Pass (keptRows8) 304 := .add kept8_17 (by decide +kernel)
theorem kept8_19 : Pass (keptRows8) 320 := .add kept8_18 (by decide +kernel)
theorem kept8_20 : Pass (keptRows8) 336 := .add kept8_19 (by decide +kernel)
theorem kept8 : Pass (keptRows8) 340 := .add kept8_20 (by decide +kernel)

theorem pool9_0 : Pass (optCoarse q9 rates a9 9 7) 4 := .add .first (by decide +kernel)
theorem pool9 : Pass (optCoarse q9 rates a9 9 7) 8 := .add pool9_0 (by decide +kernel)

def keptRows9 := optBill (optEnds Span.terminalLevels 7 9 u9) rates a9 key indexMap 9 7
theorem kept9_0 : Pass (keptRows9) 16 := .add .first (by decide +kernel)
theorem kept9_1 : Pass (keptRows9) 32 := .add kept9_0 (by decide +kernel)
theorem kept9_2 : Pass (keptRows9) 48 := .add kept9_1 (by decide +kernel)
theorem kept9_3 : Pass (keptRows9) 64 := .add kept9_2 (by decide +kernel)
theorem kept9_4 : Pass (keptRows9) 80 := .add kept9_3 (by decide +kernel)
theorem kept9_5 : Pass (keptRows9) 96 := .add kept9_4 (by decide +kernel)
theorem kept9_6 : Pass (keptRows9) 112 := .add kept9_5 (by decide +kernel)
theorem kept9_7 : Pass (keptRows9) 128 := .add kept9_6 (by decide +kernel)
theorem kept9_8 : Pass (keptRows9) 144 := .add kept9_7 (by decide +kernel)
theorem kept9_9 : Pass (keptRows9) 160 := .add kept9_8 (by decide +kernel)
theorem kept9_10 : Pass (keptRows9) 176 := .add kept9_9 (by decide +kernel)
theorem kept9_11 : Pass (keptRows9) 192 := .add kept9_10 (by decide +kernel)
theorem kept9_12 : Pass (keptRows9) 208 := .add kept9_11 (by decide +kernel)
theorem kept9_13 : Pass (keptRows9) 224 := .add kept9_12 (by decide +kernel)
theorem kept9_14 : Pass (keptRows9) 240 := .add kept9_13 (by decide +kernel)
theorem kept9_15 : Pass (keptRows9) 256 := .add kept9_14 (by decide +kernel)
theorem kept9_16 : Pass (keptRows9) 272 := .add kept9_15 (by decide +kernel)
theorem kept9_17 : Pass (keptRows9) 288 := .add kept9_16 (by decide +kernel)
theorem kept9_18 : Pass (keptRows9) 304 := .add kept9_17 (by decide +kernel)
theorem kept9_19 : Pass (keptRows9) 320 := .add kept9_18 (by decide +kernel)
theorem kept9_20 : Pass (keptRows9) 336 := .add kept9_19 (by decide +kernel)
theorem kept9 : Pass (keptRows9) 340 := .add kept9_20 (by decide +kernel)

theorem pool10_0 : Pass (optCoarse q10 rates a10 10 7) 4 := .add .first (by decide +kernel)
theorem pool10 : Pass (optCoarse q10 rates a10 10 7) 8 := .add pool10_0 (by decide +kernel)

def keptRows10 := optBill (optEnds Span.terminalLevels 7 10 u10) rates a10 key indexMap 10 7
theorem kept10_0 : Pass (keptRows10) 16 := .add .first (by decide +kernel)
theorem kept10_1 : Pass (keptRows10) 32 := .add kept10_0 (by decide +kernel)
theorem kept10_2 : Pass (keptRows10) 48 := .add kept10_1 (by decide +kernel)
theorem kept10_3 : Pass (keptRows10) 64 := .add kept10_2 (by decide +kernel)
theorem kept10_4 : Pass (keptRows10) 80 := .add kept10_3 (by decide +kernel)
theorem kept10_5 : Pass (keptRows10) 96 := .add kept10_4 (by decide +kernel)
theorem kept10_6 : Pass (keptRows10) 112 := .add kept10_5 (by decide +kernel)
theorem kept10_7 : Pass (keptRows10) 128 := .add kept10_6 (by decide +kernel)
theorem kept10_8 : Pass (keptRows10) 144 := .add kept10_7 (by decide +kernel)
theorem kept10_9 : Pass (keptRows10) 160 := .add kept10_8 (by decide +kernel)
theorem kept10_10 : Pass (keptRows10) 176 := .add kept10_9 (by decide +kernel)
theorem kept10_11 : Pass (keptRows10) 192 := .add kept10_10 (by decide +kernel)
theorem kept10_12 : Pass (keptRows10) 208 := .add kept10_11 (by decide +kernel)
theorem kept10_13 : Pass (keptRows10) 224 := .add kept10_12 (by decide +kernel)
theorem kept10_14 : Pass (keptRows10) 240 := .add kept10_13 (by decide +kernel)
theorem kept10_15 : Pass (keptRows10) 256 := .add kept10_14 (by decide +kernel)
theorem kept10_16 : Pass (keptRows10) 272 := .add kept10_15 (by decide +kernel)
theorem kept10_17 : Pass (keptRows10) 288 := .add kept10_16 (by decide +kernel)
theorem kept10_18 : Pass (keptRows10) 304 := .add kept10_17 (by decide +kernel)
theorem kept10_19 : Pass (keptRows10) 320 := .add kept10_18 (by decide +kernel)
theorem kept10_20 : Pass (keptRows10) 336 := .add kept10_19 (by decide +kernel)
theorem kept10 : Pass (keptRows10) 340 := .add kept10_20 (by decide +kernel)


end Uniform2754.LateProduct.Fast.Bank.Run.Shared.N7
