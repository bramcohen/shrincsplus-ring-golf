import Uniform2754CallsOwner
namespace Uniform2754.Calls.Wire.Opening
open Alias29.Shortage (Ans merkleNodeOf)
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 4800
set_option exponentiation.threshold 600
variable {m : ℕ} (h : Packet → Ans)
def intact (a : Column m 7) := ∀ d : Fin 7, Function.Injective (merkleNodeOf ∘ a d.succ)
def clear (a : Column m 7) := Function.Injective (merkleNodeOf ∘ a 0)
def sound (a : Column m 7) := intact a ∧ clear a
end
end Uniform2754.Calls.Wire.Opening
