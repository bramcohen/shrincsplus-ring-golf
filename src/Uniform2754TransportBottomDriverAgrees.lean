import Uniform2754TransportBottomDriverVacant
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label Half)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A : Type} {n : ℕ} (w : Layout K) (a : K → Accepted) (u : Setup K A)
variable (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
 (pg : Raw sz Bool) (d : Tape n) (U : Table)
def Installed : Prop :=
 ∀ i k, (plan w a u draw s pg (gate w) (vacant w a u) n).key d i = some k → U k = d i
end
end Uniform2754.Compiler.Tape
