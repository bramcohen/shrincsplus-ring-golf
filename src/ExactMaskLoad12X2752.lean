import ExactMaskSparse2752
import ExactMaskThreshold2752
namespace Alias29.PairLite.Tape.P1.Load12
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile
set_option maxHeartbeats 650000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1200000
set_option Elab.async false

-- WidthRun12 masks, b=10 down to b=2.
def masks : List Nat := (eval% Threshold.masksAt 12)

def sheets : List Compact.Sheet := (eval% RunData.sparse 12 8 masks 9 (Compact.terminal 12))
def runQ : RunData := ⟨12,8,masks,sheets⟩

theorem step0 : runQ.Valid 0 := by
  refine runQ.byRanges 0 [6, 13, 27, 42] (by decide +kernel) ?_
  intro i hi
  change i ≤ 4 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step0

theorem step1 : runQ.Valid 1 := by
  refine runQ.byRanges 1 [4, 10, 14, 23, 38, 54] (by decide +kernel) ?_
  intro i hi
  change i ≤ 6 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step1

theorem step2 : runQ.Valid 2 := by
  refine runQ.byRanges 2 [4, 9, 12, 18, 28, 38, 47, 64] (by decide +kernel) ?_
  intro i hi
  change i ≤ 8 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step2

theorem step3 : runQ.Valid 3 := by
  refine runQ.byRanges 3 [3, 9, 11, 15, 22, 36, 39, 46, 57] (by decide +kernel) ?_
  intro i hi
  change i ≤ 9 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step3

theorem step4 : runQ.Valid 4 := by
  refine runQ.byRanges 4 [3, 8, 11, 14, 19, 26, 36, 39, 45, 54, 63] (by decide +kernel) ?_
  intro i hi
  change i ≤ 11 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step4

theorem step5 : runQ.Valid 5 := by
  refine runQ.byRanges 5 [2, 5, 9, 11, 14, 18, 22, 29, 37, 40, 46, 54, 63, 73] (by decide +kernel) ?_
  intro i hi
  change i ≤ 14 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step5

theorem step6 : runQ.Valid 6 := by
  refine runQ.byRanges 6 [2, 6, 10, 13, 17, 22, 29, 37, 40, 46, 54, 63, 72] (by decide +kernel) ?_
  intro i hi
  change i ≤ 13 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step6

theorem step7 : runQ.Valid 7 := by
  refine runQ.byRanges 7 [4, 9, 13, 18, 24, 36, 40, 46, 55, 64, 73] (by decide +kernel) ?_
  intro i hi
  change i ≤ 11 at hi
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

theorem cap16 : opening 16 12 8 (runQ.prior 9) ≤ 3960792428557748586089 * 16^12 := by decide +kernel
#print axioms cap16
theorem cap32 : opening 32 12 8 (runQ.prior 9) ≤ 888650420868822413780 * 32^12 := by decide +kernel
#print axioms cap32
theorem cap64 : opening 64 12 8 (runQ.prior 9) ≤ 235369402269627438661 * 64^12 := by decide +kernel
#print axioms cap64
end Alias29.PairLite.Tape.P1.Load12

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Load12
theorem replay12 : ReplayBound 12 := by
  refine ofRunData runQ allStages ?_
  intro k
  fin_cases k
  · exact cap16
  · exact cap32
  · exact cap64
#print axioms replay12
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
