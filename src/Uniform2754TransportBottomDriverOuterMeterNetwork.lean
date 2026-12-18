import Uniform2754TransportBottomDriverOuterMeterComparison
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
abbrev Ticket := Option (Salt × _root_.Alias29.Digest.Answer)
structure Network where
  sz : Sizes
  c : Common sz
  ss : Place → Spec sz
  fallback : Feed sz
  source : ∀ p, let s := ss p
    Data → Cursor (Owner s.m) (Book s.m) → (Owner s.m × Coord → Finset Label) →
      Channel sz (Owner s.m × Coord)
namespace Network
variable (x : Network) (q : ℕ) (h : DigTab) (o : Message → Ticket)
def master : Common x.sz :=
  { x.c with
    adv := underCap x.c.adv q
    fallback := ⟨fun es k => match frame k with
      | none => x.c.fallback.read es k
      | some j => x.fallback.digest es k (h j),
      fun es m => x.fallback.issue es m (o m)⟩ }
def rows (p : Place) : Spec x.sz :=
  { x.ss p with src := fun e y f => (x.source p e y f).responding frame h o }
def baseH : DigTab := fun _ => none
def baseline := x.master q baseH (fun _ => none)
def specs := x.rows baseH (fun _ => none)
variable (U : Table)
def feed : Feed x.sz :=
  ⟨fun es m v => (response (x.master q baseH (fun _ => v)) (x.rows baseH (fun _ => v))
    U (fun _ : Fin q => 0)).sign es m,x.fallback.digest⟩
def engine : Engine := ⟨x.sz,x.baseline q,x.specs,x.feed q U⟩
theorem safe (L : ℕ) (perm : permitted q L) : (x.engine q U).c.tree.Safe L :=
  under_safe _ _ _ _ _ _ perm
#print axioms safe
end Network
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
