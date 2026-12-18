import Uniform2754WorkerCoverPackStep
import Uniform2754WorkerCoverPackZero
namespace Uniform2754.EndCoverDP.Pack
open EndCovers

set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

theorem agree_zero (k : ℕ) (hk : k < 78) : coverCount 0 k = coeff 0 k := by
  rw [← digit_packed (by decide : 0 ≤ 2) hk, packed_zero]
  have h : ∀ j : Fin 78, digit j.val (table 0 78) = coeff 0 j.val := by decide +kernel
  exact h ⟨k, hk⟩

#print axioms agree_zero
end Uniform2754.EndCoverDP.Pack
