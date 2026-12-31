import ExactMaskSparse2752
import ExactMaskThreshold2752
namespace Alias29.PairLite.Tape.P1.Load24
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile
set_option maxHeartbeats 650000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1200000
set_option Elab.async false

-- WidthRun24 masks, b=10 down to b=2.
def masks : List Nat := (eval% Threshold.masksAt 24)

def sheets : List Compact.Sheet := (eval% RunData.sparse 24 8 masks 9 (Compact.terminal 24))
def runQ : RunData := ⟨24,8,masks,sheets⟩

theorem step0 : runQ.Valid 0 := by
  refine runQ.byRanges 0 [4, 9, 12, 16, 23, 37, 41, 50, 63] (by decide +kernel) ?_
  intro i hi
  change i ≤ 9 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step0

theorem step1 : runQ.Valid 1 := by
  refine runQ.byRanges 1 [3, 7, 10, 13, 16, 20, 28, 37, 40, 46, 54, 59, 72] (by decide +kernel) ?_
  intro i hi
  change i ≤ 13 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step1

theorem step2 : runQ.Valid 2 := by
  refine runQ.byRanges 2 [2, 5, 9, 11, 14, 18, 22, 28, 36, 38, 41, 46, 54, 58, 64, 72] (by decide +kernel) ?_
  intro i hi
  change i ≤ 16 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step2

theorem step3 : runQ.Valid 3 := by
  refine runQ.byRanges 3 [2, 5, 9, 11, 13, 15, 18, 22, 27, 34, 38, 41, 45, 49, 55, 59, 64, 72] (by decide +kernel) ?_
  intro i hi
  change i ≤ 18 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step3

theorem step4 : runQ.Valid 4 := by
  refine runQ.byRanges 4 [2, 5, 8, 10, 12, 14, 16, 19, 23, 28, 35, 38, 40, 42, 45, 49, 54, 56, 59, 64, 68, 74] (by decide +kernel) ?_
  intro i hi
  change i ≤ 22 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step4

theorem step5 : runQ.Valid 5 := by
  refine runQ.byRanges 5 [2, 5, 8, 10, 12, 14, 16, 18, 21, 25, 29, 36, 38, 40, 42, 45, 48, 52, 55, 57, 60, 64, 67, 72, 75] (by decide +kernel) ?_
  intro i hi
  change i ≤ 25 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step5

theorem step6 : runQ.Valid 6 := by
  refine runQ.byRanges 6 [2, 4, 6, 9, 11, 13, 15, 17, 20, 23, 27, 31, 36, 38, 40, 42, 45, 48, 53, 56, 59, 63, 65, 69, 73, 76] (by decide +kernel) ?_
  intro i hi
  change i ≤ 26 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step6

theorem step7 : runQ.Valid 7 := by
  refine runQ.byRanges 7 [4, 8, 11, 14, 18, 23, 28, 35, 39, 43, 47, 53, 57, 62, 66, 72, 76] (by decide +kernel) ?_
  intro i hi
  change i ≤ 17 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step7

theorem step8 : runQ.Valid 8 := by
  refine runQ.byRanges 8 [36, 71] (by decide +kernel) ?_
  intro i hi
  change i ≤ 2 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step8

theorem allStages : ∀ i, i < 9 → runQ.Valid i := by
  intro i hi
  interval_cases i
  · exact step0
  · exact step1
  · exact step2
  · exact step3
  · exact step4
  · exact step5
  · exact step6
  · exact step7
  · exact step8
#print axioms allStages

theorem cap16 : opening 16 24 8 (runQ.prior 9) ≤ 4315418314356909939104235 * 16^24 := by decide +kernel
#print axioms cap16
theorem cap32 : opening 32 24 8 (runQ.prior 9) ≤ 776158416644517194544321 * 32^24 := by decide +kernel
#print axioms cap32
theorem cap64 : opening 64 24 8 (runQ.prior 9) ≤ 194119437159585036410342 * 64^24 := by decide +kernel
#print axioms cap64
end Alias29.PairLite.Tape.P1.Load24

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Load24
theorem replay24 : ReplayBound 24 := by
  refine ofRunData runQ allStages ?_
  intro k
  fin_cases k
  · exact cap16
  · exact cap32
  · exact cap64
#print axioms replay24
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
