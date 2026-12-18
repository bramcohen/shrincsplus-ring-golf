import TrioEnvelope
namespace Short2755.Primary.TrioCross
open Trio
open Windows Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 5000

theorem siblings16 : Cells.weight Windows.G 6 * ActiveCert.size 6 *
      (scaledOut 30892412 + 3/2048*scaledOut 5823547437) ≤ 8830898/10^12 := by decide +kernel
#print axioms siblings16

theorem siblings17 : Cells.weight Windows.G 7 * ActiveCert.size 7 *
      (scaledOut 56232035 + 3/2048*scaledOut 10255943599) ≤ 9130697/10^12 := by decide +kernel
#print axioms siblings17

theorem siblings18 : Cells.weight Windows.G 8 * ActiveCert.size 8 *
      (scaledOut 100414645 + 3/2048*scaledOut 17712203383) ≤ 8747907/10^12 := by decide +kernel
#print axioms siblings18

end Short2755.Primary.TrioCross
