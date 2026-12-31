import ExactMaskSparse2752
import ExactMaskThreshold2752
namespace Alias29.PairLite.Tape.P1.Load17
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile
set_option maxHeartbeats 650000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1200000
set_option Elab.async false

-- WidthRun17 masks, b=10 down to b=2.
def masks : List Nat := (eval% Threshold.masksAt 17)

def sheets : List Compact.Sheet := (eval% RunData.sparse 17 8 masks 9 (Compact.terminal 17))
def runQ : RunData := ⟨17,8,masks,sheets⟩

theorem step0 : runQ.Valid 0 := by
  refine runQ.byRanges 0 [4, 10, 14, 23, 37, 46, 64] (by decide +kernel) ?_
  intro i hi
  change i ≤ 7 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step0

theorem step1 : runQ.Valid 1 := by
  refine runQ.byRanges 1 [4, 9, 12, 17, 26, 37, 42, 54, 64] (by decide +kernel) ?_
  intro i hi
  change i ≤ 9 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step1

theorem step2 : runQ.Valid 2 := by
  refine runQ.byRanges 2 [3, 9, 11, 14, 19, 27, 37, 41, 49, 58, 72] (by decide +kernel) ?_
  intro i hi
  change i ≤ 11 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step2

theorem step3 : runQ.Valid 3 := by
  refine runQ.byRanges 3 [2, 5, 9, 11, 14, 18, 23, 32, 38, 42, 49, 56, 64] (by decide +kernel) ?_
  intro i hi
  change i ≤ 13 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step3

theorem step4 : runQ.Valid 4 := by
  refine runQ.byRanges 4 [2, 5, 9, 11, 14, 18, 22, 28, 36, 38, 41, 46, 54, 58, 65, 74] (by decide +kernel) ?_
  intro i hi
  change i ≤ 16 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step4

theorem step5 : runQ.Valid 5 := by
  refine runQ.byRanges 5 [2, 5, 8, 10, 12, 14, 17, 20, 24, 29, 36, 38, 41, 45, 49, 55, 59, 64, 72] (by decide +kernel) ?_
  intro i hi
  change i ≤ 19 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step5

theorem step6 : runQ.Valid 6 := by
  refine runQ.byRanges 6 [2, 5, 9, 11, 13, 15, 18, 22, 27, 33, 37, 40, 44, 49, 55, 59, 64, 70, 77] (by decide +kernel) ?_
  intro i hi
  change i ≤ 19 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step6

theorem step7 : runQ.Valid 7 := by
  refine runQ.byRanges 7 [4, 9, 13, 17, 22, 28, 36, 40, 45, 51, 57, 63, 67, 74] (by decide +kernel) ?_
  intro i hi
  change i ≤ 14 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step7

theorem step8 : runQ.Valid 8 := by
  refine runQ.byRanges 8 [37, 78] (by decide +kernel) ?_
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

theorem cap16 : opening 16 17 8 (runQ.prior 9) ≤ 106180550152374117735121 * 16^17 := by decide +kernel
#print axioms cap16
theorem cap32 : opening 32 17 8 (runQ.prior 9) ≤ 22339635881544586560644 * 32^17 := by decide +kernel
#print axioms cap32
theorem cap64 : opening 64 17 8 (runQ.prior 9) ≤ 5770657797253465656780 * 64^17 := by decide +kernel
#print axioms cap64
end Alias29.PairLite.Tape.P1.Load17

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Load17
theorem replay17 : ReplayBound 17 := by
  refine ofRunData runQ allStages ?_
  intro k
  fin_cases k
  · exact cap16
  · exact cap32
  · exact cap64
#print axioms replay17
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
