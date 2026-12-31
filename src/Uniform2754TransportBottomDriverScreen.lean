import Uniform2754TransportBottomDriverAccount
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A D : Type} {n : ℕ}
variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
 (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
 (pg : Raw sz Bool) (d : Tape n)
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
def active (state : Session sz × (K × Coord → Bool)) : Prop :=
 match state.1.1 with
 | .ask q _ => selectedRegion w q
 | _ => False
def screen (j : ℕ) := active w (walk w a u draw s pg (gate w) d j)
end
end Uniform2754.Compiler.Tape
