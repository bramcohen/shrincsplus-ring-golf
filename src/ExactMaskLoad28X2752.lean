import ExactMaskSparse2752
import ExactMaskThreshold2752
namespace Alias29.PairLite.Tape.P1.Load28
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile
set_option maxHeartbeats 650000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1200000
set_option Elab.async false

-- WidthRun28 masks, b=10 down to b=2.
def masks : List Nat := (eval% Threshold.masksAt 28)

def sheets : List Compact.Sheet := (eval% RunData.sparse 28 9 masks 9 (Compact.terminal 28))
def runQ : RunData := ⟨28,9,masks,sheets⟩

theorem step0 : runQ.Valid 0 := by
  refine runQ.byRanges 0 [4, 9, 11, 14, 19, 28, 37, 41, 49, 57, 69] (by decide +kernel) ?_
  intro i hi
  change i ≤ 11 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step0

theorem step1 : runQ.Valid 1 := by
  refine runQ.byRanges 1 [3, 7, 10, 13, 16, 20, 27, 36, 38, 41, 46, 54, 58, 64, 73] (by decide +kernel) ?_
  intro i hi
  change i ≤ 15 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step1

theorem step2 : runQ.Valid 2 := by
  refine runQ.byRanges 2 [2, 5, 9, 11, 13, 15, 18, 22, 27, 36, 38, 41, 45, 49, 55, 59, 65, 73] (by decide +kernel) ?_
  intro i hi
  change i ≤ 18 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step2

theorem step3 : runQ.Valid 3 := by
  refine runQ.byRanges 3 [2, 5, 8, 10, 12, 14, 16, 19, 23, 28, 36, 38, 40, 43, 46, 50, 55, 58, 63, 67, 73] (by decide +kernel) ?_
  intro i hi
  change i ≤ 21 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step3

theorem step4 : runQ.Valid 4 := by
  refine runQ.byRanges 4 [2, 5, 8, 10, 12, 14, 16, 19, 22, 25, 29, 36, 38, 40, 42, 45, 49, 54, 56, 59, 63, 65, 69, 73, 76] (by decide +kernel) ?_
  intro i hi
  change i ≤ 25 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step4

theorem step5 : runQ.Valid 5 := by
  refine runQ.byRanges 5 [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 23, 26, 30, 36, 38, 40, 42, 44, 46, 49, 52, 55, 57, 59, 62, 64, 67, 70, 73, 76] (by decide +kernel) ?_
  intro i hi
  change i ≤ 30 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step5

theorem step6 : runQ.Valid 6 := by
  refine runQ.byRanges 6 [2, 4, 6, 9, 10, 12, 14, 16, 18, 20, 23, 26, 30, 36, 38, 40, 42, 44, 46, 49, 52, 55, 57, 59, 62, 64, 67, 70, 73, 76, 80] (by decide +kernel) ?_
  intro i hi
  change i ≤ 31 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step6

theorem step7 : runQ.Valid 7 := by
  refine runQ.byRanges 7 [4, 8, 11, 14, 18, 22, 27, 33, 38, 41, 45, 49, 54, 58, 63, 67, 71, 75, 80] (by decide +kernel) ?_
  intro i hi
  change i ≤ 19 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step7

theorem step8 : runQ.Valid 8 := by
  refine runQ.byRanges 8 [35, 67] (by decide +kernel) ?_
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

theorem cap16 : opening 16 28 9 (runQ.prior 9) ≤ 27781366232334212577332587 * 16^28 := by decide +kernel
#print axioms cap16
theorem cap32 : opening 32 28 9 (runQ.prior 9) ≤ 4375535129671579929686071 * 32^28 := by decide +kernel
#print axioms cap32
theorem cap64 : opening 64 28 9 (runQ.prior 9) ≤ 1067607806413527155889053 * 64^28 := by decide +kernel
#print axioms cap64
end Alias29.PairLite.Tape.P1.Load28

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Load28
theorem replay28 : ReplayBound 28 := by
  refine ofRunData runQ allStages ?_
  intro k
  fin_cases k
  · exact cap16
  · exact cap32
  · exact cap64
#print axioms replay28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
