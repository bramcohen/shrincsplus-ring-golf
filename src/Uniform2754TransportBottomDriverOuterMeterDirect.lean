import Uniform2754TransportBottomDriverOuterMeterComparison
namespace Uniform2754.Compiler.Tape
noncomputable section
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
end Network
end Services
end Joint
end Outer
end
noncomputable section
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
theorem target_same :
    atQuery (x.baseline q) x.specs U = atQuery (x.master q h o) (x.rows h o) U := by
  funext k
  simp only [atQuery,Config.menus,Config.layout,Config.actual,core,baseline,specs,rows,master]

end Services.Network
end Joint
end Outer
end
noncomputable section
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
end Services.Network
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
