import ExactMaskSparse2752
import ExactMaskThreshold2752
namespace Alias29.PairLite.Tape.P1.Load25
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile
set_option maxHeartbeats 650000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1200000
set_option Elab.async false

-- WidthRun25 masks, b=10 down to b=2.
def masks : List Nat := (eval% Threshold.masksAt 25)

def sheets : List Compact.Sheet := (eval% RunData.sparse 25 8 masks 9 (Compact.terminal 25))
def runQ : RunData := ⟨25,8,masks,sheets⟩

theorem step0 : runQ.Valid 0 := by
  refine runQ.byRanges 0 [4, 9, 11, 15, 21, 36, 39, 46, 55, 65] (by decide +kernel) ?_
  intro i hi
  change i ≤ 10 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step0

theorem step1 : runQ.Valid 1 := by
  refine runQ.byRanges 1 [3, 7, 10, 13, 16, 20, 28, 37, 40, 45, 52, 58, 67] (by decide +kernel) ?_
  intro i hi
  change i ≤ 13 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step1

theorem step2 : runQ.Valid 2 := by
  refine runQ.byRanges 2 [2, 5, 9, 11, 14, 17, 21, 28, 36, 38, 41, 45, 50, 56, 63, 68] (by decide +kernel) ?_
  intro i hi
  change i ≤ 16 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step2

theorem step3 : runQ.Valid 3 := by
  refine runQ.byRanges 3 [2, 5, 9, 11, 13, 15, 18, 22, 27, 33, 37, 39, 42, 46, 51, 56, 61, 66, 73] (by decide +kernel) ?_
  intro i hi
  change i ≤ 19 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step3

theorem step4 : runQ.Valid 4 := by
  refine runQ.byRanges 4 [2, 5, 8, 10, 12, 14, 16, 19, 22, 26, 31, 36, 38, 40, 42, 45, 49, 54, 56, 59, 64, 67, 72, 76] (by decide +kernel) ?_
  intro i hi
  change i ≤ 24 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step4

theorem step5 : runQ.Valid 5 := by
  refine runQ.byRanges 5 [2, 5, 8, 10, 12, 14, 16, 18, 21, 24, 28, 33, 37, 39, 41, 43, 46, 49, 53, 56, 59, 63, 65, 69, 73, 76] (by decide +kernel) ?_
  intro i hi
  change i ≤ 26 at hi
  interval_cases i <;> as_aux_lemma => decide +kernel
#print axioms step5

theorem step6 : runQ.Valid 6 := by
  refine runQ.byRanges 6 [2, 4, 6, 9, 11, 13, 15, 17, 19, 22, 25, 29, 35, 37, 39, 41, 43, 46, 49, 53, 56, 59, 63, 65, 69, 73, 76] (by decide +kernel) ?_
  intro i hi
  change i ≤ 27 at hi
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

theorem cap16 : opening 16 25 8 (runQ.prior 9) ≤ 6997847622482497883394008 * 16^25 := by decide +kernel
#print axioms cap16
theorem cap32 : opening 32 25 8 (runQ.prior 9) ≤ 1217356520157723898280904 * 32^25 := by decide +kernel
#print axioms cap32
theorem cap64 : opening 64 25 8 (runQ.prior 9) ≤ 302492591369167615433533 * 64^25 := by decide +kernel
#print axioms cap64
end Alias29.PairLite.Tape.P1.Load25

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Load25
theorem replay25 : ReplayBound 25 := by
  refine ofRunData runQ allStages ?_
  intro k
  fin_cases k
  · exact cap16
  · exact cap32
  · exact cap64
#print axioms replay25
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
