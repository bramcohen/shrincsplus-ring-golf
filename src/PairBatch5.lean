import PairBatchFast
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
set_option maxHeartbeats 200000000
set_option maxRecDepth 30000
def v72 : ℕ := 0xfe010
theorem check72 : block (true,true,true) (false,true,false) = v72 := by rw [fastBlock]; decide +kernel
def v73 : ℕ := 0xfe010
theorem check73 : block (true,true,true) (true,true,false) = v73 := by rw [fastBlock]; decide +kernel
def v74 : ℕ := 0xfe010
theorem check74 : block (true,true,true) (false,false,true) = v74 := by rw [fastBlock]; decide +kernel
def v75 : ℕ := 0xfe010
theorem check75 : block (true,true,true) (true,false,true) = v75 := by rw [fastBlock]; decide +kernel
def v76 : ℕ := 0xfe010
theorem check76 : block (true,true,true) (false,true,true) = v76 := by rw [fastBlock]; decide +kernel
def v77 : ℕ := 0xfe010
theorem check77 : block (true,true,true) (true,true,true) = v77 := by rw [fastBlock]; decide +kernel
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
