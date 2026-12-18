import Uniform2754WorkerCoverPackStep
import Uniform2754WorkerCoverPackZero
namespace Uniform2754.EndCoverDP.Pack
open EndCovers

set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

theorem packed_one : packed 1 = table 1 78 := by decide +kernel

theorem agree_one (k : ℕ) (hk : k < 78) : coverCount 1 k = coeff 1 k := by
  rw [← digit_packed (by decide : 1 ≤ 2) hk, packed_one]
  have h : ∀ j : Fin 78, digit j.val (table 1 78) = coeff 1 j.val := by decide +kernel
  exact h ⟨k, hk⟩

#print axioms packed_one
#print axioms agree_one
end Uniform2754.EndCoverDP.Pack
