import Uniform2754TransportBottomDriverReady
import Uniform2754TransportBottomDriverResolver
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport (Table original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 10000
variable {sz : Sizes} {K A : Type}
def closure (seed : K × Coord → Bool) (i : K × Coord) :=
 decide (∀ r, Forward r → (∀ j, seed j = true → r j = true) → r i = true)
abbrev Grants (sz : Sizes) (K : Type) := History sz → Message → K × Coord → Bool
variable (g : Grants sz K)
def publicSet : History sz → K × Coord → Bool
 | [] => fun _ => false
 | .read .. :: es => publicSet es
 | .issue m _ :: es => closure (fun i => publicSet es i || g es m i)
variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
 (draw : Output K → Label → Extra) (p : Service sz (K × Coord))
def install : Service sz (K × Coord) where
 grant es m := closure (fun i => publicSet p.grant es i || p.grant es m i)
 sign := p.sign
 answer es q v := resolver w a u draw v q (p.answer es q v)
variable (pg : Programs sz) (sk : SecretKey) (h : Hash) (t : Raw sz Bool)
end
end Uniform2754.Compiler
