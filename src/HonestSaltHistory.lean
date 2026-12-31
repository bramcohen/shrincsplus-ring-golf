import HonestSaltWire
namespace Alias29.Contest.SaltWire
open ShrincsGolf RiscvZkvm.Rv64 Alias29.SignRetry
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {S : Type} {fuel slots : Nat} {s : MachineState} {h seen : Hash}
def hide (s : MachineState) (h : Hash) : Hash :=
 fun q => if q ∈ Set.range (message s) then 0 else h q
def index (s : MachineState) (h : Hash) (i : Nat) :=
 stream s (h (seed s)) (BitVec.ofNat 64 i)
attribute [local irreducible] stream message seed index
variable {step : Hash → Visit S Unit}
end
end Alias29.Contest.SaltWire
