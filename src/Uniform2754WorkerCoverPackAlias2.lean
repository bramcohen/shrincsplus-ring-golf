import Uniform2754WorkerCoverPackStep
import Uniform2754WorkerCoverPackZero
namespace Uniform2754.EndCoverDP.Pack
open EndCovers

set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

theorem packed_two : packed 2 = table 2 78 := by decide +kernel

theorem agree_two (k : ℕ) (hk : k < 78) : coverCount 2 k = coeff 2 k := by
  rw [← digit_packed (by decide : 2 ≤ 2) hk, packed_two]
  have h : ∀ j : Fin 78, digit j.val (table 2 78) = coeff 2 j.val := by decide +kernel
  exact h ⟨k, hk⟩

#print axioms packed_two
#print axioms agree_two
end Uniform2754.EndCoverDP.Pack
