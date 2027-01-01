import PairBatchFast
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
set_option maxHeartbeats 200000000
set_option maxRecDepth 30000
def v42 : ℕ := eval% proposal (false,false,true) (false,true,false)
theorem check42 : block (false,false,true) (false,true,false) = v42 := by rw [fastBlock]; decide +kernel
def v43 : ℕ := eval% proposal (false,false,true) (true,true,false)
theorem check43 : block (false,false,true) (true,true,false) = v43 := by rw [fastBlock]; decide +kernel
def v44 : ℕ := eval% proposal (false,false,true) (false,false,true)
theorem check44 : block (false,false,true) (false,false,true) = v44 := by rw [fastBlock]; decide +kernel
def v50 : ℕ := eval% proposal (true,false,true) (false,false,false)
theorem check50 : block (true,false,true) (false,false,false) = v50 := by rw [fastBlock]; decide +kernel
def v51 : ℕ := eval% proposal (true,false,true) (true,false,false)
theorem check51 : block (true,false,true) (true,false,false) = v51 := by rw [fastBlock]; decide +kernel
def v52 : ℕ := eval% proposal (true,false,true) (false,true,false)
theorem check52 : block (true,false,true) (false,true,false) = v52 := by rw [fastBlock]; decide +kernel
#print axioms check42
#print axioms check43
#print axioms check44
#print axioms check50
#print axioms check51
#print axioms check52
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
