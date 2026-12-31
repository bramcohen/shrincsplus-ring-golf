import Uniform2752FinalPProductCellCommonV2
import Uniform2752FinalPProductCell7_16Data
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell7_16
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section
def Oe7_16 : ExactOffers := exactOffersOf 7 16 rad7_16 quota7_16 sharedEBank
theorem hOe7_16 : OffersOK 7 Oe7_16 :=
 offersOK_of_receipt (receipt7_16 : Receipt 7 V7_16 (offersOf 7 16 rad7_16 quota7_16 sharedEBank) G7_16)
theorem receiptV2_7_16 : Receipt 7 V7_16 (roundOffers Oe7_16) G7_16 :=
 receiptExactOf (receipt7_16 : Receipt 7 V7_16 (offersOf 7 16 rad7_16 quota7_16 sharedEBank) G7_16)
#print axioms hOe7_16
#print axioms receiptV2_7_16
end
end Uniform2754.ChainDetailed.Product.Cell7_16
