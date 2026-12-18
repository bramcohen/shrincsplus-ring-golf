import Uniform2754ChainCompactFullQuote
import Uniform2754ChainCompactStore
import Uniform2754ChainCompactRows
namespace Uniform2754.ChainCompact.Full.Pilot
set_option maxHeartbeats 5000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 200000

def check (q b : ℕ) (s : Mix.State) (i : ℕ) (high : Bool) :=
  let p := Page.Dataset.store q 16
  decide (2^52 ≤ Page.code p q b s high) && accepts Page.Rows.blob p q 16 b s i high

theorem root : check 1 0 ⟨1,0,0,0,0⟩ 16 false = true := by decide +kernel
theorem mid : check 3 5 ⟨1,0,0,1,0⟩ 16 true = true := by decide +kernel
theorem mixed : check 8 5 ⟨2,0,0,2,0⟩ 16 true = true := by decide +kernel
theorem last : check 8 10 ⟨2,0,0,2,0⟩ 16 false = true := by decide +kernel
#print axioms mixed
end Uniform2754.ChainCompact.Full.Pilot
