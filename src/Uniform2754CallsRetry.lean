import Uniform2754Calls
namespace Uniform2754.Calls.Retry
open Alt131 (ZR Z1 Z3)
open Uniform2754.Signing Finset BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {H Ω : Type} [Fintype Ω]
structure Attempt (H : Type) where
 calls : ℕ
 retry : Option H
end
end Uniform2754.Calls.Retry
