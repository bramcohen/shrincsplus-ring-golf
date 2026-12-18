import Uniform2754TransportBottomDriverOuterServicePanel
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
variable {sz : Sizes} {D K A : Type} {n : ℕ}
variable (m : Width) (p : Place) (a : Owner m → Accepted) (u : Setup (Owner m) A)
    (T : Table) (s : Service sz (Owner m × Coord)) (d : Tape n)
    (choice : Route sz) (fallback : Replies sz) (parts : Panel sz)
def actual (t : Raw sz Bool) : Run :=
  ⟨sz, Owner m × Coord, installed m p a u T s d choice fallback parts, t,
    original ((physicalLayout m p).build a u)⟩
theorem stepAt (included : parts p = some (portion m p a u T s d)) (state : Session sz)
    (hlen : state.2.length < n) (e : View Empty) :
    Run.compatible (installed m p a u T s d choice fallback parts)
      (joined fallback choice parts).plain state
      (grantView s.grant state (original ((physicalLayout m p).build a u))) e := by
  rcases state with ⟨b,es⟩
  cases b with
  | done => trivial
  | ask q k =>
    intro _
    exact joined_read m p a u T s d choice fallback parts es included q hlen
  | sign msg k =>
    exact joined_sign m p a u T s d choice fallback parts es included msg
theorem matched (included : parts p = some (portion m p a u T s d)) (t : Raw sz Bool) :
    Run.Meets (actual m p a u T s d choice fallback parts t)
      ((joined fallback choice parts).driver t) n := by
  let w := physicalLayout m p
  let x := original (w.build a u)
  let g := installed m p a u T s d choice fallback parts
  refine ⟨sz, Owner m × Coord,Empty,g,(joined fallback choice parts).plain,t,x,Empty.elim,rfl,rfl,?_⟩
  intro i hi l r _
  have hlen : (l.state i).2.length < n := lt_of_le_of_lt (current g t x i).1 hi
  have eq : l.view i = grantView s.grant (l.state i) x :=
    revealed w a u (physicalDraw w a u T) (taped (suppliedService m p s choice fallback parts)
      (gate w) d) t x i
  rw [eq]
  exact stepAt m p a u T s d choice fallback parts included (l.state i) hlen _
#print axioms matched
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
