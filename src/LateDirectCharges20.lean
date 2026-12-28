import LateDirectFrames20
import LateDirectReuseBills

namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared.N20
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

theorem pool8_0 : Pass (optCoarse q8 rates a8 8 20) 4 := .add .first (by decide +kernel)
theorem pool8 : Pass (optCoarse q8 rates a8 8 20) 21 := .add pool8_0 (by decide +kernel)

def keptRows8 := optBill (optEnds Span.terminalLevels 20 8 u8) rates a8 key indexMap 8 20
theorem kept8_0 : Pass (keptRows8) 32 := .add .first (by decide +kernel)
theorem kept8_1 : Pass (keptRows8) 64 := .add kept8_0 (by decide +kernel)
theorem kept8_2 : Pass (keptRows8) 96 := .add kept8_1 (by decide +kernel)
theorem kept8_3 : Pass (keptRows8) 128 := .add kept8_2 (by decide +kernel)
theorem kept8_4 : Pass (keptRows8) 160 := .add kept8_3 (by decide +kernel)
theorem kept8_5 : Pass (keptRows8) 192 := .add kept8_4 (by decide +kernel)
theorem kept8_6 : Pass (keptRows8) 224 := .add kept8_5 (by decide +kernel)
theorem kept8_7 : Pass (keptRows8) 256 := .add kept8_6 (by decide +kernel)
theorem kept8_8 : Pass (keptRows8) 288 := .add kept8_7 (by decide +kernel)
theorem kept8_9 : Pass (keptRows8) 320 := .add kept8_8 (by decide +kernel)
theorem kept8_10 : Pass (keptRows8) 352 := .add kept8_9 (by decide +kernel)
theorem kept8_11 : Pass (keptRows8) 384 := .add kept8_10 (by decide +kernel)
theorem kept8_12 : Pass (keptRows8) 416 := .add kept8_11 (by decide +kernel)
theorem kept8_13 : Pass (keptRows8) 448 := .add kept8_12 (by decide +kernel)
theorem kept8_14 : Pass (keptRows8) 480 := .add kept8_13 (by decide +kernel)
theorem kept8_15 : Pass (keptRows8) 512 := .add kept8_14 (by decide +kernel)
theorem kept8_16 : Pass (keptRows8) 544 := .add kept8_15 (by decide +kernel)
theorem kept8_17 : Pass (keptRows8) 576 := .add kept8_16 (by decide +kernel)
theorem kept8_18 : Pass (keptRows8) 608 := .add kept8_17 (by decide +kernel)
theorem kept8_19 : Pass (keptRows8) 640 := .add kept8_18 (by decide +kernel)
theorem kept8_20 : Pass (keptRows8) 672 := .add kept8_19 (by decide +kernel)
theorem kept8_21 : Pass (keptRows8) 704 := .add kept8_20 (by decide +kernel)
theorem kept8_22 : Pass (keptRows8) 736 := .add kept8_21 (by decide +kernel)
theorem kept8_23 : Pass (keptRows8) 768 := .add kept8_22 (by decide +kernel)
theorem kept8_24 : Pass (keptRows8) 800 := .add kept8_23 (by decide +kernel)
theorem kept8 : Pass (keptRows8) 811 := .add kept8_24 (by decide +kernel)

theorem pool9_0 : Pass (optCoarse q9 rates a9 9 20) 4 := .add .first (by decide +kernel)
theorem pool9 : Pass (optCoarse q9 rates a9 9 20) 21 := .add pool9_0 (by decide +kernel)

def keptRows9 := optBill (optEnds Span.terminalLevels 20 9 u9) rates a9 key indexMap 9 20
theorem kept9_0 : Pass (keptRows9) 32 := .add .first (by decide +kernel)
theorem kept9_1 : Pass (keptRows9) 64 := .add kept9_0 (by decide +kernel)
theorem kept9_2 : Pass (keptRows9) 96 := .add kept9_1 (by decide +kernel)
theorem kept9_3 : Pass (keptRows9) 128 := .add kept9_2 (by decide +kernel)
theorem kept9_4 : Pass (keptRows9) 160 := .add kept9_3 (by decide +kernel)
theorem kept9_5 : Pass (keptRows9) 192 := .add kept9_4 (by decide +kernel)
theorem kept9_6 : Pass (keptRows9) 224 := .add kept9_5 (by decide +kernel)
theorem kept9_7 : Pass (keptRows9) 256 := .add kept9_6 (by decide +kernel)
theorem kept9_8 : Pass (keptRows9) 288 := .add kept9_7 (by decide +kernel)
theorem kept9_9 : Pass (keptRows9) 320 := .add kept9_8 (by decide +kernel)
theorem kept9_10 : Pass (keptRows9) 352 := .add kept9_9 (by decide +kernel)
theorem kept9_11 : Pass (keptRows9) 384 := .add kept9_10 (by decide +kernel)
theorem kept9_12 : Pass (keptRows9) 416 := .add kept9_11 (by decide +kernel)
theorem kept9_13 : Pass (keptRows9) 448 := .add kept9_12 (by decide +kernel)
theorem kept9_14 : Pass (keptRows9) 480 := .add kept9_13 (by decide +kernel)
theorem kept9_15 : Pass (keptRows9) 512 := .add kept9_14 (by decide +kernel)
theorem kept9_16 : Pass (keptRows9) 544 := .add kept9_15 (by decide +kernel)
theorem kept9_17 : Pass (keptRows9) 576 := .add kept9_16 (by decide +kernel)
theorem kept9_18 : Pass (keptRows9) 608 := .add kept9_17 (by decide +kernel)
theorem kept9_19 : Pass (keptRows9) 640 := .add kept9_18 (by decide +kernel)
theorem kept9_20 : Pass (keptRows9) 672 := .add kept9_19 (by decide +kernel)
theorem kept9_21 : Pass (keptRows9) 704 := .add kept9_20 (by decide +kernel)
theorem kept9_22 : Pass (keptRows9) 736 := .add kept9_21 (by decide +kernel)
theorem kept9_23 : Pass (keptRows9) 768 := .add kept9_22 (by decide +kernel)
theorem kept9_24 : Pass (keptRows9) 800 := .add kept9_23 (by decide +kernel)
theorem kept9 : Pass (keptRows9) 811 := .add kept9_24 (by decide +kernel)

theorem pool10_0 : Pass (optCoarse q10 rates a10 10 20) 4 := .add .first (by decide +kernel)
theorem pool10 : Pass (optCoarse q10 rates a10 10 20) 21 := .add pool10_0 (by decide +kernel)

def keptRows10 := optBill (optEnds Span.terminalLevels 20 10 u10) rates a10 key indexMap 10 20
theorem kept10_0 : Pass (keptRows10) 32 := .add .first (by decide +kernel)
theorem kept10_1 : Pass (keptRows10) 64 := .add kept10_0 (by decide +kernel)
theorem kept10_2 : Pass (keptRows10) 96 := .add kept10_1 (by decide +kernel)
theorem kept10_3 : Pass (keptRows10) 128 := .add kept10_2 (by decide +kernel)
theorem kept10_4 : Pass (keptRows10) 160 := .add kept10_3 (by decide +kernel)
theorem kept10_5 : Pass (keptRows10) 192 := .add kept10_4 (by decide +kernel)
theorem kept10_6 : Pass (keptRows10) 224 := .add kept10_5 (by decide +kernel)
theorem kept10_7 : Pass (keptRows10) 256 := .add kept10_6 (by decide +kernel)
theorem kept10_8 : Pass (keptRows10) 288 := .add kept10_7 (by decide +kernel)
theorem kept10_9 : Pass (keptRows10) 320 := .add kept10_8 (by decide +kernel)
theorem kept10_10 : Pass (keptRows10) 352 := .add kept10_9 (by decide +kernel)
theorem kept10_11 : Pass (keptRows10) 384 := .add kept10_10 (by decide +kernel)
theorem kept10_12 : Pass (keptRows10) 416 := .add kept10_11 (by decide +kernel)
theorem kept10_13 : Pass (keptRows10) 448 := .add kept10_12 (by decide +kernel)
theorem kept10_14 : Pass (keptRows10) 480 := .add kept10_13 (by decide +kernel)
theorem kept10_15 : Pass (keptRows10) 512 := .add kept10_14 (by decide +kernel)
theorem kept10_16 : Pass (keptRows10) 544 := .add kept10_15 (by decide +kernel)
theorem kept10_17 : Pass (keptRows10) 576 := .add kept10_16 (by decide +kernel)
theorem kept10_18 : Pass (keptRows10) 608 := .add kept10_17 (by decide +kernel)
theorem kept10_19 : Pass (keptRows10) 640 := .add kept10_18 (by decide +kernel)
theorem kept10_20 : Pass (keptRows10) 672 := .add kept10_19 (by decide +kernel)
theorem kept10_21 : Pass (keptRows10) 704 := .add kept10_20 (by decide +kernel)
theorem kept10_22 : Pass (keptRows10) 736 := .add kept10_21 (by decide +kernel)
theorem kept10_23 : Pass (keptRows10) 768 := .add kept10_22 (by decide +kernel)
theorem kept10_24 : Pass (keptRows10) 800 := .add kept10_23 (by decide +kernel)
theorem kept10 : Pass (keptRows10) 811 := .add kept10_24 (by decide +kernel)


end Uniform2754.LateProduct.Fast.Bank.Run.Shared.N20
