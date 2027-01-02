import ProductScalarBHelper
import ProductScalar26_32Cuts2752Table

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

theorem blk4_ok_26_32 : checkBlockStep fullLow 26 32 4 (valT_26_32 4) (valT_26_32 5) = true := blkCuts5 2 5 9 15

theorem blk5_ok_26_32 : checkBlockStep fullLow 26 32 5 (valT_26_32 5) (valT_26_32 6) = true := blkCuts5 2 5 9 15

theorem blk6_ok_26_32 : checkBlockStep fullLow 26 32 6 (valT_26_32 6) (valT_26_32 7) = true := blkCuts5 2 5 9 15

theorem blk7_ok_26_32 : checkBlockStep fullLow 26 32 7 (valT_26_32 7) (valT_26_32 8) = true := blkCuts5 2 5 9 15

end Uniform2754.ChainDetailed.Product
