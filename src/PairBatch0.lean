import PairBatchFast
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
set_option maxHeartbeats 200000000
set_option maxRecDepth 30000
def v00 : ℕ := eval% proposal (false,false,false) (false,false,false)
theorem check00 : block (false,false,false) (false,false,false) = v00 := by rw [fastBlock]; decide +kernel
def v10 : ℕ := eval% proposal (true,false,false) (false,false,false)
theorem check10 : block (true,false,false) (false,false,false) = v10 := by rw [fastBlock]; decide +kernel
def v11 : ℕ := eval% proposal (true,false,false) (true,false,false)
theorem check11 : block (true,false,false) (true,false,false) = v11 := by rw [fastBlock]; decide +kernel
def v20 : ℕ := eval% proposal (false,true,false) (false,false,false)
theorem check20 : block (false,true,false) (false,false,false) = v20 := by rw [fastBlock]; decide +kernel
def v21 : ℕ := eval% proposal (false,true,false) (true,false,false)
theorem check21 : block (false,true,false) (true,false,false) = v21 := by rw [fastBlock]; decide +kernel
def v22 : ℕ := eval% proposal (false,true,false) (false,true,false)
theorem check22 : block (false,true,false) (false,true,false) = v22 := by rw [fastBlock]; decide +kernel
#print axioms check00
#print axioms check10
#print axioms check11
#print axioms check20
#print axioms check21
#print axioms check22
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
