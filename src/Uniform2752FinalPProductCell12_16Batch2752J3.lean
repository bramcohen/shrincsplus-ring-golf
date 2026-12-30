import Uniform2752FinalPProductCell12_16Batch2752J4
import ShrinkBatchThree2752

/-! Compact joint certificates, ShrinkBatch2752.py. -/
namespace Uniform2754.ChainDetailed.Product.Cell12_16.BatchProbe
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.CellCommon.Sparse
open Uniform2754.ChainDetailed.Product.SharedEBank (sharedEBank)
set_option autoImplicit false
set_option Elab.async false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def t : PairBank := eval% config.candidate3

private theorem audit_ok : checkRange 0 256 (config.test3 t) = true := by
    refine by_slices 256 4 (by decide) ?_
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel

private theorem rows_ok : checkRange 0 2002 (config.row 3 t) = true := by
    refine by_slices 2002 32 (by decide) ?_
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel

theorem valid3 : config.Valid 3 :=
  config.finish3 t (by decide) valid4 (by decide +kernel) audit_ok rows_ok

theorem step_block_3 : checkRange 0 2002 (checkStepAt 12 16 9 rad12_16 quota12_16 stateBankCell sharedEBank panelOnes panelMask 3 bank3_12_16 bank4_12_16) = true :=
  valid3.2

#print axioms step_block_3
#print axioms audit_ok
#print axioms rows_ok
#print axioms valid3
end Uniform2754.ChainDetailed.Product.Cell12_16.BatchProbe
