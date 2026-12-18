import Alias29CostLiteral
namespace Short2755.Primary.RootGame.Alias29.Reentry
set_option maxHeartbeats 9000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 65000
theorem tightMean :
    2840308813/10^11 ≤ tableCost (literalPrice true) ∧ tableCost (literalPrice true) ≤ 2840308814/10^11 := by
  decide +kernel
theorem tightDirect :
    1326651236/10^11 ≤ tableCost (literalPrice false) ∧ tableCost (literalPrice false) ≤ 1326651237/10^11 := by
  decide +kernel
#print axioms tightMean
#print axioms tightDirect
end Short2755.Primary.RootGame.Alias29.Reentry
