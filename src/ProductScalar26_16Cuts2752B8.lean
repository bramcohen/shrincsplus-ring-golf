import ProductScalarBHelper
import ProductScalar26_16Cuts2752Table

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

theorem blk8_ok_26_16 : checkBlockStep fullLow 26 16 8 (valT_26_16 8) (valT_26_16 9) = true := blkCuts5 2 5 9 15

theorem blk9_ok_26_16 : checkBlockStep fullLow 26 16 9 (valT_26_16 9) (valT_26_16 10) = true := blkCuts5 2 5 9 15

theorem blk10_ok_26_16 : checkBlockStep fullLow 26 16 10 (valT_26_16 10) (valT_26_16 11) = true := blkCuts5 2 5 9 15

end Uniform2754.ChainDetailed.Product
