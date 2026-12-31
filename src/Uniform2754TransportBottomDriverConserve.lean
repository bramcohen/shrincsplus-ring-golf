import Uniform2754TransportBottomDriverUntouched
import Uniform2754TransportBottomDriverRetained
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
structure Config where
 m : Width
 pos : Place
 key : Menu.Answer
 policy : Bottom.EnvironmentData → Calls.Request
 fuel : ℕ
 again : List (Owner m)
 fs : List (Visit (physicalLayout m pos))
 sz : Sizes
 pg : Programs sz
 tp : Coins
 adv : Adversary sz
 setup : SetupAt m sz
namespace Config
variable (z : Config)
abbrev layout := physicalLayout z.m z.pos
abbrev actual := Success z.m z.pos z.key z.policy
abbrev good := successes z.m z.pos z.key z.policy z.fuel
abbrev Outcome := Cursor (Owner z.m) (Book z.m)
variable (T : Table) (out : z.Outcome) (h : z.actual T z.fuel out)
def menus := menusAt z.m z.pos z.key z.policy T z.fuel out h
def study := studyAt z.m z.pos z.key z.policy T z.fuel out h z.again z.fs
def cfg := z.setup (evidence z.policy T) out
 (z.layout.build (z.menus T out h) (z.study T out h)).excluded
include h in
end Config
end
end Uniform2754.Compiler.Tape
