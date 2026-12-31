import PairBatchFast
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
set_option maxHeartbeats 200000000
set_option maxRecDepth 30000
def v53 : ℕ := eval% proposal (true,false,true) (true,true,false)
theorem check53 : block (true,false,true) (true,true,false) = v53 := by rw [fastBlock]; decide +kernel
def v54 : ℕ := eval% proposal (true,false,true) (false,false,true)
theorem check54 : block (true,false,true) (false,false,true) = v54 := by rw [fastBlock]; decide +kernel
def v55 : ℕ := eval% proposal (true,false,true) (true,false,true)
theorem check55 : block (true,false,true) (true,false,true) = v55 := by rw [fastBlock]; decide +kernel
def v60 : ℕ := eval% proposal (false,true,true) (false,false,false)
theorem check60 : block (false,true,true) (false,false,false) = v60 := by rw [fastBlock]; decide +kernel
def v61 : ℕ := eval% proposal (false,true,true) (true,false,false)
theorem check61 : block (false,true,true) (true,false,false) = v61 := by rw [fastBlock]; decide +kernel
def v62 : ℕ := eval% proposal (false,true,true) (false,true,false)
theorem check62 : block (false,true,true) (false,true,false) = v62 := by rw [fastBlock]; decide +kernel
#print axioms check53
#print axioms check54
#print axioms check55
#print axioms check60
#print axioms check61
#print axioms check62
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
