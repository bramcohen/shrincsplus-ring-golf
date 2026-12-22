import Uniform2753GroupedPrice
import Uniform2754LateProductData

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.PacketCounts
noncomputable section

/-- Integer packet charges at scale 2^192, with the 2^16 factor denominator absorbed. -/
def tariff (n u c : ℕ) : Prices :=
  integerPage n (2^176) (_root_.Uniform2754.LateProduct.V n u c)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.PacketCounts
