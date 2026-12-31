import Uniform2754TransportBottomDriverOuterScene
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
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
open Channel
namespace Scene
variable (x : Scene) (q : ℕ) (T : Table) (L : ℕ) (w : Row) (perm : permitted q L)
def pack (perm : permitted q L) : MiddleBlock q L w :=
 if h : ∃ o, x.z.actual T x.z.fuel o then x.here q T _ h.choose_spec L w perm
 else x.idle q L w
variable (r : Starts) (H : DigTab)
def hit (t : Tape q) :=
 signal x.game ((x.pack q T (2^40) tightO (.inl rfl)).terminal t r H)
end Scene
end Outer
end
end Uniform2754.Compiler.Tape
