import ExactMaskSparse2752
import ExactMaskThreshold2752
namespace Alias29.PairLite.Tape.P1.Load9
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile
set_option maxHeartbeats 650000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1200000
set_option Elab.async false

-- WidthRun9 masks, b=10 down to b=2.
def masks : List Nat := (eval% Threshold.masksAt 9)

def sheets : List Compact.Sheet := (eval% RunData.sparse 9 8 masks 9 (Compact.terminal 9))
def runQ : RunData := ⟨9,8,masks,sheets⟩

theorem step0 : runQ.Valid 0 := by
  refine runQ.byRanges 0 [9, 18, 39] (by decide +kernel) ?_
  intro i hi
  change i ≤ 3 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step0

theorem step1 : runQ.Valid 1 := by
  refine runQ.byRanges 1 [6, 13, 27, 43] (by decide +kernel) ?_
  intro i hi
  change i ≤ 4 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step1

theorem step2 : runQ.Valid 2 := by
  refine runQ.byRanges 2 [4, 10, 14, 27, 39, 55] (by decide +kernel) ?_
  intro i hi
  change i ≤ 6 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step2

theorem step3 : runQ.Valid 3 := by
  refine runQ.byRanges 3 [4, 10, 14, 22, 37, 46, 64] (by decide +kernel) ?_
  intro i hi
  change i ≤ 7 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step3

theorem step4 : runQ.Valid 4 := by
  refine runQ.byRanges 4 [3, 9, 12, 18, 27, 37, 45, 55] (by decide +kernel) ?_
  intro i hi
  change i ≤ 8 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step4

theorem step5 : runQ.Valid 5 := by
  refine runQ.byRanges 5 [3, 9, 11, 15, 21, 32, 39, 46, 57] (by decide +kernel) ?_
  intro i hi
  change i ≤ 9 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step5

theorem step6 : runQ.Valid 6 := by
  refine runQ.byRanges 6 [3, 9, 11, 15, 22, 33, 39, 47, 59] (by decide +kernel) ?_
  intro i hi
  change i ≤ 9 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step6

theorem step7 : runQ.Valid 7 := by
  refine runQ.byRanges 7 [5, 11, 17, 26, 37, 45, 55, 67] (by decide +kernel) ?_
  intro i hi
  change i ≤ 8 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step7

theorem step8 : runQ.Valid 8 := by
  refine runQ.byRanges 8 [45] (by decide +kernel) ?_
  intro i hi
  change i ≤ 1 at hi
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

theorem cap16 : opening 16 9 8 (runQ.prior 9) ≤ 325946827647861056077 * 16^9 := by decide +kernel
#print axioms cap16
theorem cap32 : opening 32 9 8 (runQ.prior 9) ≤ 75965713743600042149 * 32^9 := by decide +kernel
#print axioms cap32
theorem cap64 : opening 64 9 8 (runQ.prior 9) ≤ 20630613142305512681 * 64^9 := by decide +kernel
#print axioms cap64
end Alias29.PairLite.Tape.P1.Load9

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Load9
theorem replay9 : ReplayBound 9 := by
  refine ofRunData runQ allStages ?_
  intro k
  fin_cases k
  · exact cap16
  · exact cap32
  · exact cap64
#print axioms replay9
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
