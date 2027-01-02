import PairBatchFast
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
set_option maxHeartbeats 200000000
set_option maxRecDepth 30000
def v30 : ℕ := eval% proposal (true,true,false) (false,false,false)
theorem check30 : block (true,true,false) (false,false,false) = v30 := by rw [fastBlock]; decide +kernel
def v31 : ℕ := eval% proposal (true,true,false) (true,false,false)
theorem check31 : block (true,true,false) (true,false,false) = v31 := by rw [fastBlock]; decide +kernel
def v32 : ℕ := eval% proposal (true,true,false) (false,true,false)
theorem check32 : block (true,true,false) (false,true,false) = v32 := by rw [fastBlock]; decide +kernel
def v33 : ℕ := eval% proposal (true,true,false) (true,true,false)
theorem check33 : block (true,true,false) (true,true,false) = v33 := by rw [fastBlock]; decide +kernel
def v40 : ℕ := eval% proposal (false,false,true) (false,false,false)
theorem check40 : block (false,false,true) (false,false,false) = v40 := by rw [fastBlock]; decide +kernel
def v41 : ℕ := eval% proposal (false,false,true) (true,false,false)
theorem check41 : block (false,false,true) (true,false,false) = v41 := by rw [fastBlock]; decide +kernel
#print axioms check30
#print axioms check31
#print axioms check32
#print axioms check33
#print axioms check40
#print axioms check41
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
