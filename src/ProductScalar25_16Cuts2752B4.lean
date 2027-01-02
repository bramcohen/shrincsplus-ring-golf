import ProductScalarBHelper
import ProductScalar25_16Cuts2752Table

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

theorem blk4_ok_25_16 : checkBlockStep fullLow 25 16 4 (valT_25_16 4) (valT_25_16 5) = true := blkCuts5 2 5 9 15

theorem blk5_ok_25_16 : checkBlockStep fullLow 25 16 5 (valT_25_16 5) (valT_25_16 6) = true := blkCuts5 2 5 9 15

theorem blk6_ok_25_16 : checkBlockStep fullLow 25 16 6 (valT_25_16 6) (valT_25_16 7) = true := blkCuts5 2 5 9 15

theorem blk7_ok_25_16 : checkBlockStep fullLow 25 16 7 (valT_25_16 7) (valT_25_16 8) = true := blkCuts5 2 5 9 15

end Uniform2754.ChainDetailed.Product
