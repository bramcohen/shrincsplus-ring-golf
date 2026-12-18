import Uniform2754TransportBottomDriverOuterMeterDirect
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
open Channel
variable (x : Network) (q : ℕ) (h : DigTab) (o : Message → Ticket) (U : Table)

set_option maxRecDepth 1400
attribute [local irreducible] frame opening
variable (es : History x.sz) (k : Query)
def lookup (idx : Option (Salt × Message)) :=
  match idx with
  | none => x.c.fallback.read es k
  | some j => x.fallback.digest es k (h j)
def runtime (decode : Query → Option (Salt × Message)) : Common x.sz :=
  { x.c with adv := underCap x.c.adv q
             fallback := ⟨fun hst k => x.lookup h hst k (decode k),
               fun hst m => x.fallback.issue hst m (o m)⟩ }
variable (decode : Query → Option (Salt × Message))
theorem fixed (e : decode k = none) :
    (x.runtime q h o decode).fallback.read es k = x.c.fallback.read es k := by
  change x.lookup h es k (decode k) = _
  rw [e]
  rfl
theorem fixed2 (j : Salt × Message) (e : decode k = some j) :
    (x.runtime q h o decode).fallback.read es k = x.fallback.digest es k (h j) := by
  change x.lookup h es k (decode k) = _
  rw [e]
  rfl

variable (d : Tape q)
theorem entry_rt (p : Place) :
    entry (x.runtime q h o decode) (x.rows h o p) p U d =
    if ht : x.has U p then some (x.branch q h o U d p ht) else none := by rfl
def start := x.runtime q baseH (fun _ => none) frame
def machine : Engine := ⟨x.sz,x.start q,x.specs,x.feed q U⟩
#print axioms fixed
#print axioms fixed2
#print axioms entry_rt
end Services.Network
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
