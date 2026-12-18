import TrioEnvelope
namespace Short2755.Primary.Trio
open Windows Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 5000

def Contact16 := transfer 6 2347061653 407395654504
theorem budget16 (h : Contact16) : averageCost 6 ≤ 660/10^6 := by
  apply (applyTransfer h).trans
  exact (show Cells.weight Windows.G 6 * ActiveCert.size 6 *
      (scaledOut 2347061653 + 3/2048*scaledOut 407395654504) ≤ 660/10^6 by decide +kernel)
#print axioms budget16

def Contact17 := transfer 7 4155616087 677310059568
theorem budget17 (h : Contact17) : averageCost 7 ≤ 660/10^6 := by
  apply (applyTransfer h).trans
  exact (show Cells.weight Windows.G 7 * ActiveCert.size 7 *
      (scaledOut 4155616087 + 3/2048*scaledOut 677310059568) ≤ 660/10^6 by decide +kernel)
#print axioms budget17

def Contact18 := transfer 8 7221639173 1107664637301
theorem budget18 (h : Contact18) : averageCost 8 ≤ 613/10^6 := by
  apply (applyTransfer h).trans
  exact (show Cells.weight Windows.G 8 * ActiveCert.size 8 *
      (scaledOut 7221639173 + 3/2048*scaledOut 1107664637301) ≤ 613/10^6 by decide +kernel)
#print axioms budget18

end Short2755.Primary.Trio
