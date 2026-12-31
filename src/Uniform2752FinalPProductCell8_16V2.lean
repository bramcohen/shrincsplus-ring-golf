import Uniform2752FinalPProductCellCommonV2
import Uniform2752FinalPProductCell8_16Data
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell8_16
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section
def Oe8_16 : ExactOffers := exactOffersOf 8 16 rad8_16 quota8_16 sharedEBank
theorem hOe8_16 : OffersOK 8 Oe8_16 :=
 offersOK_of_receipt (receipt8_16 : Receipt 8 V8_16 (offersOf 8 16 rad8_16 quota8_16 sharedEBank) G8_16)
theorem receiptV2_8_16 : Receipt 8 V8_16 (roundOffers Oe8_16) G8_16 :=
 receiptExactOf (receipt8_16 : Receipt 8 V8_16 (offersOf 8 16 rad8_16 quota8_16 sharedEBank) G8_16)
#print axioms hOe8_16
#print axioms receiptV2_8_16
end
end Uniform2754.ChainDetailed.Product.Cell8_16
