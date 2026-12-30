import Uniform2752FinalPProductCell12_16Batch2752Defs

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
private def t : PairBank := eval% config.candidate 10

private theorem audit_ok : checkRange 0 64 (config.test 10 t) = true := by
    refine by_slices 64 1 (by decide) ?_
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel

private theorem rows_ok : checkRange 0 2002 (config.row 10 t) = true := by
    refine by_slices 2002 64 (by decide) ?_
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel

theorem valid10 : config.Valid 10 :=
  config.finish 10 t (by decide) (by decide) (by decide) (by decide +kernel) audit_ok rows_ok

theorem step_block_10 : checkRange 0 2002 (checkStepAt 12 16 9 rad12_16 quota12_16 stateBankCell sharedEBank panelOnes panelMask 10 bank10_12_16 bank11_12_16) = true :=
  valid10.2

#print axioms step_block_10
#print axioms audit_ok
#print axioms rows_ok
#print axioms valid10
end Uniform2754.ChainDetailed.Product.Cell12_16.BatchProbe
