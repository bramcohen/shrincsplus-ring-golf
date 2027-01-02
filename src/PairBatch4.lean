import PairBatchFast
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
set_option maxHeartbeats 200000000
set_option maxRecDepth 30000
def v63 : ℕ := eval% proposal (false,true,true) (true,true,false)
theorem check63 : block (false,true,true) (true,true,false) = v63 := by rw [fastBlock]; decide +kernel
def v64 : ℕ := eval% proposal (false,true,true) (false,false,true)
theorem check64 : block (false,true,true) (false,false,true) = v64 := by rw [fastBlock]; decide +kernel
def v65 : ℕ := eval% proposal (false,true,true) (true,false,true)
theorem check65 : block (false,true,true) (true,false,true) = v65 := by rw [fastBlock]; decide +kernel
def v66 : ℕ := eval% proposal (false,true,true) (false,true,true)
theorem check66 : block (false,true,true) (false,true,true) = v66 := by rw [fastBlock]; decide +kernel
def v70 : ℕ := eval% proposal (true,true,true) (false,false,false)
theorem check70 : block (true,true,true) (false,false,false) = v70 := by rw [fastBlock]; decide +kernel
def v71 : ℕ := eval% proposal (true,true,true) (true,false,false)
theorem check71 : block (true,true,true) (true,false,false) = v71 := by rw [fastBlock]; decide +kernel
#print axioms check63
#print axioms check64
#print axioms check65
#print axioms check66
#print axioms check70
#print axioms check71
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
