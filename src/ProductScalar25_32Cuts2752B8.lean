import ProductScalarBHelper
import ProductScalar25_32Cuts2752Table

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

theorem blk8_ok_25_32 : checkBlockStep fullLow 25 32 8 (valT_25_32 8) (valT_25_32 9) = true := blkCuts5 2 5 9 15

theorem blk9_ok_25_32 : checkBlockStep fullLow 25 32 9 (valT_25_32 9) (valT_25_32 10) = true := blkCuts5 2 5 9 15

theorem blk10_ok_25_32 : checkBlockStep fullLow 25 32 10 (valT_25_32 10) (valT_25_32 11) = true := blkCuts5 2 5 9 15

end Uniform2754.ChainDetailed.Product
