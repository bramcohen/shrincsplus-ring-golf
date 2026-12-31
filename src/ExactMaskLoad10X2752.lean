import ExactMaskSparse2752
import ExactMaskThreshold2752
namespace Alias29.PairLite.Tape.P1.Load10
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile
set_option maxHeartbeats 650000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1200000
set_option Elab.async false

-- WidthRun10 masks, b=10 down to b=2.
def masks : List Nat := (eval% Threshold.masksAt 10)

def sheets : List Compact.Sheet := (eval% RunData.sparse 10 8 masks 9 (Compact.terminal 10))
def runQ : RunData := ⟨10,8,masks,sheets⟩

theorem step0 : runQ.Valid 0 := by
  refine runQ.byRanges 0 [9, 14, 36, 54] (by decide +kernel) ?_
  intro i hi
  change i ≤ 4 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step0

theorem step1 : runQ.Valid 1 := by
  refine runQ.byRanges 1 [5, 11, 19, 37, 54] (by decide +kernel) ?_
  intro i hi
  change i ≤ 5 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step1

theorem step2 : runQ.Valid 2 := by
  refine runQ.byRanges 2 [4, 10, 14, 23, 37, 46, 72] (by decide +kernel) ?_
  intro i hi
  change i ≤ 7 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step2

theorem step3 : runQ.Valid 3 := by
  refine runQ.byRanges 3 [4, 9, 12, 18, 27, 37, 45, 56] (by decide +kernel) ?_
  intro i hi
  change i ≤ 8 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step3

theorem step4 : runQ.Valid 4 := by
  refine runQ.byRanges 4 [3, 9, 11, 15, 22, 36, 39, 47, 63] (by decide +kernel) ?_
  intro i hi
  change i ≤ 9 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step4

theorem step5 : runQ.Valid 5 := by
  refine runQ.byRanges 5 [3, 8, 11, 14, 19, 27, 36, 39, 46, 55, 65] (by decide +kernel) ?_
  intro i hi
  change i ≤ 11 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step5

theorem step6 : runQ.Valid 6 := by
  refine runQ.byRanges 6 [3, 9, 11, 14, 19, 27, 36, 39, 46, 55, 65] (by decide +kernel) ?_
  intro i hi
  change i ≤ 11 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step6

theorem step7 : runQ.Valid 7 := by
  refine runQ.byRanges 7 [5, 10, 14, 20, 29, 39, 46, 55, 65] (by decide +kernel) ?_
  intro i hi
  change i ≤ 9 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step7

theorem step8 : runQ.Valid 8 := by
  refine runQ.byRanges 8 [42] (by decide +kernel) ?_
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

theorem cap16 : opening 16 10 8 (runQ.prior 9) ≤ 798928108565505094816 * 16^10 := by decide +kernel
#print axioms cap16
theorem cap32 : opening 32 10 8 (runQ.prior 9) ≤ 183674002159383198847 * 32^10 := by decide +kernel
#print axioms cap32
theorem cap64 : opening 64 10 8 (runQ.prior 9) ≤ 49395776325706295306 * 64^10 := by decide +kernel
#print axioms cap64
end Alias29.PairLite.Tape.P1.Load10

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Load10
theorem replay10 : ReplayBound 10 := by
  refine ofRunData runQ allStages ?_
  intro k
  fin_cases k
  · exact cap16
  · exact cap32
  · exact cap64
#print axioms replay10
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
