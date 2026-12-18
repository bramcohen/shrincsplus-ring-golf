import Uniform2754TransportBottomDriverOuterMeterPaths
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
variable (d : Tape q) (es : History x.sz)
def active (p : Place) (k : Query) :=
  ((panel (x.master q h o) (x.rows h o) U d p).bind (fun r => r.privateRead es k))
set_option maxRecDepth 1600
set_option backward.isDefEq.respectTransparency true

def has (p : Place) := ∃ y, Success (x.ss p).m p (x.ss p).key (x.ss p).policy U (x.ss p).fuel y
def chosen (p : Place) (e : x.has U p) : Cursor (Owner (x.ss p).m) (Book (x.ss p).m) := Exists.choose e
theorem chosen_ok (p : Place) (e : x.has U p) :
    Success (x.ss p).m p (x.ss p).key (x.ss p).policy U (x.ss p).fuel (x.chosen U p e) :=
  Exists.choose_spec e
def branch (p : Place) (ht : x.has U p) : Row x.sz :=
  let s := x.ss p
  let w := physicalLayout s.m p
  let y := x.chosen U p ht
  let e := x.chosen_ok U p ht
  let a := menusAt s.m p s.key s.policy U s.fuel y e
  let u := studyAt s.m p s.key s.policy U s.fuel y e s.again (s.visits p)
  let f := x.source p (evidence s.policy U) y (w.build a u).excluded
  portion s.m p a u U (f.responding frame h o) d
theorem raw (p : Place) :
    entry (x.master q h o) (x.rows h o p) p U d =
    if ht : x.has U p then some (x.branch q h o U d p ht) else none := by rfl
theorem direct (p : Place) (k : Query) :
    x.active q baseH (fun _ => none) U d es p k = x.active q h o U d es p k := by
  unfold active panel assemble
  rw [raw,raw]
  split
  · rw [sb,sb]
    rfl
  rfl
#print axioms direct
end Services.Network
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
