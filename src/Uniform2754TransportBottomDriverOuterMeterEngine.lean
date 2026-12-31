import Uniform2754TransportBottomDriverOuterMeterReader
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
namespace Joint
namespace Services
open Channel
abbrev DigGame := Game _root_.Alias29.Digest.Answer
structure Engine where
 sz : Sizes
 c : Common sz
 ss : Place → Spec sz
 f : Feed sz
namespace Engine
variable (a : Engine) (g : DigGame) (U : Table) (Q : ℕ) (t : Tape (Q-2))
 (L : ℕ) (r : Starts) (H : DigTab)
def meter := gauge a.c a.ss U zeroLabel
def channels := channel a.c a.ss U t a.f
def driver := Meter.player (a.meter U) a.c.tree (a.channels U Q) t
end Engine
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
