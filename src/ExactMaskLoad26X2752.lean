import ExactMaskSparse2752
import ExactMaskThreshold2752
namespace Alias29.PairLite.Tape.P1.Load26
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile
set_option maxHeartbeats 650000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1200000
set_option Elab.async false

-- WidthRun26 masks, b=10 down to b=2.
def masks : List Nat := (eval% Threshold.masksAt 26)

def sheets : List Compact.Sheet := (eval% RunData.sparse 26 9 masks 9 (Compact.terminal 26))
def runQ : RunData := ⟨26,9,masks,sheets⟩

theorem step0 : runQ.Valid 0 := by
  refine runQ.byRanges 0 [4, 9, 11, 14, 19, 28, 37, 41, 49, 58, 73] (by decide +kernel) ?_
  intro i hi
  change i ≤ 11 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step0

theorem step1 : runQ.Valid 1 := by
  refine runQ.byRanges 1 [3, 7, 10, 13, 16, 20, 28, 37, 40, 45, 52, 58, 66] (by decide +kernel) ?_
  intro i hi
  change i ≤ 13 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step1

theorem step2 : runQ.Valid 2 := by
  refine runQ.byRanges 2 [2, 5, 9, 11, 14, 17, 21, 27, 36, 38, 41, 45, 50, 56, 63, 67, 75] (by decide +kernel) ?_
  intro i hi
  change i ≤ 17 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step2

theorem step3 : runQ.Valid 3 := by
  refine runQ.byRanges 3 [2, 5, 9, 11, 13, 15, 18, 22, 27, 33, 37, 39, 42, 46, 51, 55, 58, 63, 67, 73] (by decide +kernel) ?_
  intro i hi
  change i ≤ 20 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step3

theorem step4 : runQ.Valid 4 := by
  refine runQ.byRanges 4 [2, 5, 8, 10, 12, 14, 16, 19, 22, 26, 31, 36, 38, 40, 42, 45, 49, 54, 56, 59, 63, 65, 70, 74] (by decide +kernel) ?_
  intro i hi
  change i ≤ 24 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step4

theorem step5 : runQ.Valid 5 := by
  refine runQ.byRanges 5 [2, 4, 6, 9, 11, 13, 15, 17, 19, 22, 25, 29, 35, 37, 39, 41, 43, 46, 49, 53, 56, 59, 62, 64, 67, 71, 74, 78] (by decide +kernel) ?_
  intro i hi
  change i ≤ 28 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step5

theorem step6 : runQ.Valid 6 := by
  refine runQ.byRanges 6 [2, 4, 6, 9, 10, 12, 14, 16, 18, 20, 23, 27, 31, 36, 38, 40, 42, 45, 47, 51, 54, 56, 58, 61, 64, 67, 71, 74, 78] (by decide +kernel) ?_
  intro i hi
  change i ≤ 29 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step6

theorem step7 : runQ.Valid 7 := by
  refine runQ.byRanges 7 [4, 8, 11, 14, 18, 22, 27, 33, 38, 42, 46, 51, 56, 60, 64, 68, 73, 77] (by decide +kernel) ?_
  intro i hi
  change i ≤ 18 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step7

theorem step8 : runQ.Valid 8 := by
  refine runQ.byRanges 8 [35, 69] (by decide +kernel) ?_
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

theorem cap16 : opening 16 26 9 (runQ.prior 9) ≤ 11063234639598400984553195 * 16^26 := by decide +kernel
#print axioms cap16
theorem cap32 : opening 32 26 9 (runQ.prior 9) ≤ 1876747877594391814725860 * 32^26 := by decide +kernel
#print axioms cap32
theorem cap64 : opening 64 26 9 (runQ.prior 9) ≤ 464378379576858773585072 * 64^26 := by decide +kernel
#print axioms cap64
end Alias29.PairLite.Tape.P1.Load26

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Load26
theorem replay26 : ReplayBound 26 := by
  refine ofRunData runQ allStages ?_
  intro k
  fin_cases k
  · exact cap16
  · exact cap32
  · exact cap64
#print axioms replay26
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
