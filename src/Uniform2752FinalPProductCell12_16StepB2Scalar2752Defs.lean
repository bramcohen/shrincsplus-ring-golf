import Uniform2752FinalPProductCell12_16StepB2Sparse2752Defs
import ShrinkScalarLeaf2752

/-! Shrink2752.md, A shared scalar alternative. -/
namespace Uniform2754.ChainDetailed.Product.Cell12_16.ScalarProbe
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.CellCommon.Sparse
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

open Uniform2754.ChainDetailed.Product.Cell12_16.SparseProbe (slotBank)

abbrev fastLeaf := Convolution.scalarLeaf 12 16 9 15 stateBankCell sharedEBank bank4_12_16
def valid (i : Nat) := audit fastLeaf 7 i 256 (slotBank.nav 8 i)

end Uniform2754.ChainDetailed.Product.Cell12_16.ScalarProbe
