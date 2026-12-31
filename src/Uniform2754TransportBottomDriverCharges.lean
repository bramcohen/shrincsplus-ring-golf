import Uniform2754TransportBottomDriverCorrect
import Uniform2754TransportBottomDriverAdaptive
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
namespace Config
variable (z : Config) {n : ℕ} (d : Tape n) (T : Table) (out : z.Outcome)
 (h : z.actual T z.fuel out)
def get (f : ∀ y, z.actual T z.fuel y → ℚ) : ℚ :=
 if r : ∃ y, z.actual T z.fuel y then f _ r.choose_spec else 0
include h in
def outputs := z.get T fun y g =>
 let a := z.menus T y g
 let u := z.study T y g
 let c := z.cfg T y g
 let draw := physicalDraw z.layout a u T
 let p := compile z.pg z.adv z.tp c.2
 1 - survival z.layout a u draw c.1 p (gate z.layout) d n
def tests (draw : Layout.Output (Owner z.m) → Label → Extra) (i : Fin n) :=
 let c := z.cfg T out h
 action z.layout (z.menus T out h) (z.study T out h) draw c.1
  (compile z.pg z.adv z.tp c.2) (gate z.layout) d i.val
include h in
end Config
end
end Uniform2754.Compiler.Tape
