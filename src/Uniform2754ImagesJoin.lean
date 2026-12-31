import Uniform2754ImagesOpen
namespace Uniform2754.Calls.Wire.Opening
open Alias29.Shortage (Ans merkleNodeOf)
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 5500
set_option exponentiation.threshold 600
variable (h : Packet → Ans)
variable (w : Width) (p : Position) (i : Fin 128) (x : Base)
def menu := (halfTree w p i x.1 x.2).get h
def valid {w : Width} (u : Side w) := sound u.1.1 ∧ sound u.1.2 ∧ sound u.2
end
end Uniform2754.Calls.Wire.Opening
