import ExactMaskSparse2752
import ExactMaskThreshold2752
namespace Alias29.PairLite.Tape.P1.Load19
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile
set_option maxHeartbeats 650000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1200000
set_option Elab.async false

-- WidthRun19 masks, b=10 down to b=2.
def masks : List Nat := (eval% Threshold.masksAt 19)

def sheets : List Compact.Sheet := (eval% RunData.sparse 19 8 masks 9 (Compact.terminal 19))
def runQ : RunData := ⟨19,8,masks,sheets⟩

theorem step0 : runQ.Valid 0 := by
  refine runQ.byRanges 0 [4, 10, 13, 19, 36, 40, 54, 72] (by decide +kernel) ?_
  intro i hi
  change i ≤ 8 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step0

theorem step1 : runQ.Valid 1 := by
  refine runQ.byRanges 1 [3, 9, 11, 14, 19, 28, 37, 41, 49, 59] (by decide +kernel) ?_
  intro i hi
  change i ≤ 10 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step1

theorem step2 : runQ.Valid 2 := by
  refine runQ.byRanges 2 [3, 7, 10, 13, 16, 21, 29, 37, 40, 46, 54, 61, 73] (by decide +kernel) ?_
  intro i hi
  change i ≤ 13 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step2

theorem step3 : runQ.Valid 3 := by
  refine runQ.byRanges 3 [2, 5, 9, 11, 14, 18, 22, 28, 36, 38, 41, 46, 54, 58, 65, 77] (by decide +kernel) ?_
  intro i hi
  change i ≤ 16 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step3

theorem step4 : runQ.Valid 4 := by
  refine runQ.byRanges 4 [2, 5, 9, 11, 13, 15, 18, 22, 27, 34, 38, 41, 45, 49, 55, 59, 65, 73] (by decide +kernel) ?_
  intro i hi
  change i ≤ 18 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step4

theorem step5 : runQ.Valid 5 := by
  refine runQ.byRanges 5 [2, 5, 8, 10, 12, 14, 16, 19, 23, 28, 36, 38, 40, 43, 46, 50, 55, 58, 63, 67, 73] (by decide +kernel) ?_
  intro i hi
  change i ≤ 21 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step5

theorem step6 : runQ.Valid 6 := by
  refine runQ.byRanges 6 [2, 5, 8, 10, 12, 14, 17, 20, 24, 29, 36, 38, 40, 43, 47, 52, 56, 60, 64, 68, 74] (by decide +kernel) ?_
  intro i hi
  change i ≤ 21 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step6

theorem step7 : runQ.Valid 7 := by
  refine runQ.byRanges 7 [4, 9, 12, 16, 20, 26, 33, 38, 42, 47, 54, 58, 64, 69, 75] (by decide +kernel) ?_
  intro i hi
  change i ≤ 15 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step7

theorem step8 : runQ.Valid 8 := by
  refine runQ.byRanges 8 [36, 72] (by decide +kernel) ?_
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

theorem cap16 : opening 16 19 8 (runQ.prior 9) ≤ 330007429150988624473691 * 16^19 := by decide +kernel
#print axioms cap16
theorem cap32 : opening 32 19 8 (runQ.prior 9) ≤ 67107273569471554996336 * 32^19 := by decide +kernel
#print axioms cap32
theorem cap64 : opening 64 19 8 (runQ.prior 9) ≤ 17187106248018010795218 * 64^19 := by decide +kernel
#print axioms cap64
end Alias29.PairLite.Tape.P1.Load19

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Load19
theorem replay19 : ReplayBound 19 := by
  refine ofRunData runQ allStages ?_
  intro k
  fin_cases k
  · exact cap16
  · exact cap32
  · exact cap64
#print axioms replay19
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
