import Uniform2754TransportBottomDriverOuterPhysicalRetry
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

namespace Services.Network
attribute [local irreducible] frame opening
set_option maxRecDepth 900
variable (z : Network) (q : ℕ) (U : Table) (d : Tape q)
    (g : History z.sz → Query → Option _root_.Alias29.Digest.Answer → BitVec 256)
def substitute : Network := {z with fallback := ⟨z.fallback.issue,g⟩}
def issued (decode : Query → Option (Salt × Message)) (es : History z.sz) (m : Message) (y : Ticket) :=
  (response (z.runtime q baseH (fun _ => y) decode) (z.rows baseH (fun _ => y)) U (fun _ : Fin q => 0)).sign es m
theorem same_abstract (decode : Query → Option (Salt × Message)) (es : History z.sz) (m : Message) (y : Ticket) :
    (z.substitute g).issued q U decode es m y = z.issued q U decode es m y := by
  exact fallback_sign (z.runtime q baseH (fun _ => y) decode) (z.rows baseH (fun _ => y)) U (fun _ : Fin q => 0)
    ((z.substitute g).runtime q baseH (fun _ => y) decode).fallback es m rfl
#print axioms same_abstract
end Services.Network
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
