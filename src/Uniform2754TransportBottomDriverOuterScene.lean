import Uniform2754TransportBottomDriverOuterGroups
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

structure Scene where
  z : Config
  source : Data → z.Outcome → (Owner z.m × Coord → Finset Label) → Channel z.sz (Owner z.m × Coord)
  game : Game _root_.Alias29.Digest.Answer
  dist : ProbComp (Option _root_.Alias29.Digest.Answer)
  law : 𝒮[accDist (config game)] = 𝒮[dist]
  quiet : game.oth = pure false
namespace Scene
variable (x : Scene) (q : ℕ) (r : Starts) (H : DigTab)
def supply : Supply := ⟨(config x.game).r0Dist,x.dist⟩
def capped : Config := { x.z with adv := underCap x.z.adv q }
def useAt : Config := { x.capped q with setup := fun a o l =>
  ((x.source a o l).responding frame H (opening (config x.game) r H),(x.z.setup a o l).2) }
variable (T : Table) (o : x.z.Outcome) (h : x.z.actual T x.z.fuel o)
def channelAt :=
  x.source (evidence x.z.policy T) o
    (x.z.layout.build (x.z.menus T o h) (x.z.study T o h)).excluded
variable (L : ℕ) (perm : permitted q L) (w : Row)
def here (perm : permitted q L) : MiddleBlock q L w :=
  (x.capped q).block T o h (x.channelAt T o h) x.game w L x.z.adv x.dist rfl perm x.law x.quiet
theorem represents (perm : permitted q L) :
    (x.useAt q r H).Represents T r H (x.here q T o h L w perm) := by
  exact ⟨o,h,x.channelAt T o h,x.z.adv,rfl,perm,rfl,rfl⟩
def idle : MiddleBlock q L w where
  sz := x.z.sz
  Index := Empty
  SetupType := Unit
  layout := ⟨Empty.elim,Empty.elim,fun i => Empty.elim i⟩
  menu := Empty.elim
  initial := ⟨fun _ _ _ _ => default,fun _ _ => default,fun _ => default,
    ⟨fun _ => none,fun _ _ _ _ => ()⟩,(),0,fun _ => False⟩
  extra := fun _ _ => (0,0,⟨0,by decide⟩)
  task := .done false
  channel := ⟨fun _ _ _ => false,fun _ _ _ _ => none,fun _ _ _ _ => 0,fun _ _ _ => 0⟩
  game := x.game
  dist := x.dist
  law := x.law
  safe := trivial
  quiet := x.quiet
#print axioms represents
end Scene

end Outer
end
end Uniform2754.Compiler.Tape
