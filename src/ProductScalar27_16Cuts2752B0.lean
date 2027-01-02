import ProductScalarBHelper
import ProductScalar27_16Cuts2752Table

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

theorem blk0_ok_27_16 : checkBlockStep fullLow 27 16 0 (valT_27_16 0) (valT_27_16 1) = true := blkCuts5 2 5 9 15

theorem blk1_ok_27_16 : checkBlockStep fullLow 27 16 1 (valT_27_16 1) (valT_27_16 2) = true := blkCuts5 2 5 9 15

theorem blk2_ok_27_16 : checkBlockStep fullLow 27 16 2 (valT_27_16 2) (valT_27_16 3) = true := blkCuts5 2 5 9 15

theorem blk3_ok_27_16 : checkBlockStep fullLow 27 16 3 (valT_27_16 3) (valT_27_16 4) = true := blkCuts5 2 5 9 15

end Uniform2754.ChainDetailed.Product
