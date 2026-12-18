import Uniform2754WorkerCoverPack
namespace Uniform2754.EndCoverDP.Pack
open EndCovers

def table (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => table c n + B^n * coeff c n

set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

theorem packed_zero : packed 0 = table 0 78 := by decide +kernel
#print axioms packed_zero
end Uniform2754.EndCoverDP.Pack
