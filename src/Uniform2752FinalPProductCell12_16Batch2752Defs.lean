import Uniform2752FinalPProductCell12_16Defs
import ShrinkBatch2752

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

def config : Batch :=
  ⟨12, 16, shiftMask3Val, rad12_16, quota12_16, bankAt12_16⟩
end Uniform2754.ChainDetailed.Product.Cell12_16.BatchProbe
