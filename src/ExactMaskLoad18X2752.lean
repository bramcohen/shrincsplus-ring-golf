import ExactMaskSparse2752
import ExactMaskThreshold2752
namespace Alias29.PairLite.Tape.P1.Load18
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile
set_option maxHeartbeats 650000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1200000
set_option Elab.async false

-- WidthRun18 masks, b=10 down to b=2.
def masks : List Nat := (eval% Threshold.masksAt 18)

def sheets : List Compact.Sheet := (eval% RunData.sparse 18 8 masks 9 (Compact.terminal 18))
def runQ : RunData := ⟨18,8,masks,sheets⟩

theorem step0 : runQ.Valid 0 := by
  refine runQ.byRanges 0 [4, 10, 14, 22, 37, 45, 58] (by decide +kernel) ?_
  intro i hi
  change i ≤ 7 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step0

theorem step1 : runQ.Valid 1 := by
  refine runQ.byRanges 1 [4, 9, 12, 17, 24, 37, 42, 54, 64] (by decide +kernel) ?_
  intro i hi
  change i ≤ 9 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step1

theorem step2 : runQ.Valid 2 := by
  refine runQ.byRanges 2 [3, 8, 11, 14, 18, 23, 35, 39, 45, 54, 63, 75] (by decide +kernel) ?_
  intro i hi
  change i ≤ 12 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step2

theorem step3 : runQ.Valid 3 := by
  refine runQ.byRanges 3 [2, 5, 9, 11, 14, 18, 22, 28, 36, 38, 41, 46, 54, 59, 68] (by decide +kernel) ?_
  intro i hi
  change i ≤ 15 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step3

theorem step4 : runQ.Valid 4 := by
  refine runQ.byRanges 4 [2, 5, 9, 11, 13, 16, 19, 23, 29, 37, 40, 44, 49, 55, 59, 65, 73] (by decide +kernel) ?_
  intro i hi
  change i ≤ 17 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step4

theorem step5 : runQ.Valid 5 := by
  refine runQ.byRanges 5 [2, 5, 8, 10, 12, 14, 16, 19, 23, 28, 36, 38, 40, 43, 47, 54, 57, 63, 67, 73] (by decide +kernel) ?_
  intro i hi
  change i ≤ 20 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step5

theorem step6 : runQ.Valid 6 := by
  refine runQ.byRanges 6 [2, 5, 9, 11, 13, 15, 18, 22, 27, 33, 37, 39, 42, 46, 51, 56, 61, 65, 72, 77] (by decide +kernel) ?_
  intro i hi
  change i ≤ 20 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step6

theorem step7 : runQ.Valid 7 := by
  refine runQ.byRanges 7 [4, 9, 12, 16, 20, 26, 34, 39, 43, 48, 54, 58, 64, 69, 76] (by decide +kernel) ?_
  intro i hi
  change i ≤ 15 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step7

theorem step8 : runQ.Valid 8 := by
  refine runQ.byRanges 8 [37, 76] (by decide +kernel) ?_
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

theorem cap16 : opening 16 18 8 (runQ.prior 9) ≤ 189021514716937587785056 * 16^18 := by decide +kernel
#print axioms cap16
theorem cap32 : opening 32 18 8 (runQ.prior 9) ≤ 39121110225791391848144 * 32^18 := by decide +kernel
#print axioms cap32
theorem cap64 : opening 64 18 8 (runQ.prior 9) ≤ 10059586999653014638613 * 64^18 := by decide +kernel
#print axioms cap64
end Alias29.PairLite.Tape.P1.Load18

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Load18
theorem replay18 : ReplayBound 18 := by
  refine ofRunData runQ allStages ?_
  intro k
  fin_cases k
  · exact cap16
  · exact cap32
  · exact cap64
#print axioms replay18
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
