import ProductScalarBHelper
import ProductScalar22_32Cuts2752Table

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

theorem blk0_ok_22_32 : checkBlockStep fullLow 22 32 0 (valT_22_32 0) (valT_22_32 1) = true := blkCuts5 2 5 9 15

theorem blk1_ok_22_32 : checkBlockStep fullLow 22 32 1 (valT_22_32 1) (valT_22_32 2) = true := blkCuts5 2 5 9 15

theorem blk2_ok_22_32 : checkBlockStep fullLow 22 32 2 (valT_22_32 2) (valT_22_32 3) = true := blkCuts5 2 5 9 15

theorem blk3_ok_22_32 : checkBlockStep fullLow 22 32 3 (valT_22_32 3) (valT_22_32 4) = true := blkCuts5 2 5 9 15

end Uniform2754.ChainDetailed.Product
