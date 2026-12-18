import PairFast
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
set_option maxHeartbeats 180000000
set_option maxRecDepth 28000

def unitAt (j : ℕ) : ℕ := 1 <<< (28*j)
def twoCodes (x y : Triple) : ℕ :=
  4*unitAt (fast 0 x y) + 4*unitAt (fast 1 x y) + 8*unitAt (fast 2 x y)
def coded (m : Mask) := wr.map fun p => (p.2,code m p.1)

def block (m n : Mask) : ℕ :=
  ((coded m).map fun p => p.1 *
    ((coded n).map fun q => q.1 * twoCodes p.2 q.2).sum).sum
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
