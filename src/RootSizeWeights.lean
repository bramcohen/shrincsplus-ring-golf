import RootActiveCertNumbers
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert
open Windows
open _root_.Short2755.Primary.Grid.Join.Measure
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 5000
def routeScale : ℚ :=
  (2^81*39*135*255^15*16773*4002/2^129)*25/
  (2^18*4992*2160-(36*614407+512*36*82+512*4992*6*2))
theorem trioInputs :
    load 6 = 16 ∧ load 7 = 17 ∧ load 8 = 18 ∧
    size 6 = routeScale ∧ size 7 = routeScale ∧ size 8 = routeScale ∧
    Cells.weight Windows.G 6 ≤ 1435507050 ∧
    Cells.weight Windows.G 7 ≤ 821176169 ∧
    Cells.weight Windows.G 8 ≤ 443653346 := by decide +kernel
#print axioms trioInputs
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert
