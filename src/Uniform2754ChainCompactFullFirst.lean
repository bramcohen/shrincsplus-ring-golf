import Uniform2754ChainCompactFullSweep
import Uniform2754ChainCompactRows
import Uniform2754ChainCompactStore
namespace Uniform2754.ChainCompact.Full.First
open Short2755.Primary.RootGame.Alias29.Reentry
set_option maxHeartbeats 12000000
set_option maxRecDepth 25000
set_option exponentiation.threshold 220000

def verify (u b : ℕ) := sweep Page.Rows.blob (Page.Dataset.store 1 u) 1 u b
theorem checked (u b : ℕ) (hu : Width u) (hb : b < 11) : verify u b = true := by
  rcases hu with rfl|rfl|rfl <;> interval_cases b <;> decide +kernel

theorem paid_all (u b : ℕ) (hu : Width u) (hb : b < 11) :
    ChainDetailed.Paid Page.Rows.blob (Page.Dataset.store 1 u) 1 u b :=
  paid _ _ _ _ _ hb (checked u b hu hb)

#print axioms paid_all
end Uniform2754.ChainCompact.Full.First
