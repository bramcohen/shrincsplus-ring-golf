import PairBatchFast
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
set_option maxHeartbeats 200000000
set_option maxRecDepth 30000
def v72 : ℕ := eval% proposal (true,true,true) (false,true,false)
theorem check72 : block (true,true,true) (false,true,false) = v72 := by rw [fastBlock]; decide +kernel
def v73 : ℕ := eval% proposal (true,true,true) (true,true,false)
theorem check73 : block (true,true,true) (true,true,false) = v73 := by rw [fastBlock]; decide +kernel
def v74 : ℕ := eval% proposal (true,true,true) (false,false,true)
theorem check74 : block (true,true,true) (false,false,true) = v74 := by rw [fastBlock]; decide +kernel
def v75 : ℕ := eval% proposal (true,true,true) (true,false,true)
theorem check75 : block (true,true,true) (true,false,true) = v75 := by rw [fastBlock]; decide +kernel
def v76 : ℕ := eval% proposal (true,true,true) (false,true,true)
theorem check76 : block (true,true,true) (false,true,true) = v76 := by rw [fastBlock]; decide +kernel
def v77 : ℕ := eval% proposal (true,true,true) (true,true,true)
theorem check77 : block (true,true,true) (true,true,true) = v77 := by rw [fastBlock]; decide +kernel
#print axioms check72
#print axioms check73
#print axioms check74
#print axioms check75
#print axioms check76
#print axioms check77
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
