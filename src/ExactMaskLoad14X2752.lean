import ExactMaskSparse2752
import ExactMaskThreshold2752
namespace Alias29.PairLite.Tape.P1.Load14
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile
set_option maxHeartbeats 650000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1200000
set_option Elab.async false

-- WidthRun14 masks, b=10 down to b=2.
def masks : List Nat := (eval% Threshold.masksAt 14)

def sheets : List Compact.Sheet := (eval% RunData.sparse 14 8 masks 9 (Compact.terminal 14))
def runQ : RunData := ⟨14,8,masks,sheets⟩

theorem step0 : runQ.Valid 0 := by
  refine runQ.byRanges 0 [5, 11, 18, 36, 45, 72] (by decide +kernel) ?_
  intro i hi
  change i ≤ 6 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step0

theorem step1 : runQ.Valid 1 := by
  refine runQ.byRanges 1 [4, 9, 12, 18, 28, 39, 51] (by decide +kernel) ?_
  intro i hi
  change i ≤ 7 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step1

theorem step2 : runQ.Valid 2 := by
  refine runQ.byRanges 2 [4, 9, 11, 15, 22, 36, 40, 49, 63] (by decide +kernel) ?_
  intro i hi
  change i ≤ 9 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step2

theorem step3 : runQ.Valid 3 := by
  refine runQ.byRanges 3 [3, 9, 11, 14, 19, 27, 36, 39, 45, 54, 63] (by decide +kernel) ?_
  intro i hi
  change i ≤ 11 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step3

theorem step4 : runQ.Valid 4 := by
  refine runQ.byRanges 4 [2, 5, 9, 11, 14, 18, 22, 29, 37, 40, 46, 54, 60, 72] (by decide +kernel) ?_
  intro i hi
  change i ≤ 14 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step4

theorem step5 : runQ.Valid 5 := by
  refine runQ.byRanges 5 [2, 5, 9, 11, 14, 18, 22, 28, 36, 38, 41, 46, 54, 58, 66] (by decide +kernel) ?_
  intro i hi
  change i ≤ 15 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step5

theorem step6 : runQ.Valid 6 := by
  refine runQ.byRanges 6 [2, 5, 9, 11, 14, 18, 22, 28, 36, 38, 42, 47, 54, 58, 65, 75] (by decide +kernel) ?_
  intro i hi
  change i ≤ 16 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step6

theorem step7 : runQ.Valid 7 := by
  refine runQ.byRanges 7 [4, 9, 13, 18, 23, 31, 38, 42, 48, 56, 64, 73] (by decide +kernel) ?_
  intro i hi
  change i ≤ 12 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step7

theorem step8 : runQ.Valid 8 := by
  refine runQ.byRanges 8 [40] (by decide +kernel) ?_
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

theorem cap16 : opening 16 14 8 (runQ.prior 9) ≤ 16268503960072780838645 * 16^14 := by decide +kernel
#print axioms cap16
theorem cap32 : opening 32 14 8 (runQ.prior 9) ≤ 3565191121716042243856 * 32^14 := by decide +kernel
#print axioms cap32
theorem cap64 : opening 64 14 8 (runQ.prior 9) ≤ 933783594913294896225 * 64^14 := by decide +kernel
#print axioms cap64
end Alias29.PairLite.Tape.P1.Load14

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Load14
theorem replay14 : ReplayBound 14 := by
  refine ofRunData runQ allStages ?_
  intro k
  fin_cases k
  · exact cap16
  · exact cap32
  · exact cap64
#print axioms replay14
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
