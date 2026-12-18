import Uniform2754TransportBottomDriverOuterServiceNormalized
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
set_option maxRecDepth 900
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency true
namespace Services
variable {sz : Sizes} {D K A : Type} {n : ℕ}
variable {U T : Table} {p : Place} {m : Width}
theorem portion_same {B : Type} (a : Owner m → Accepted) (u : Setup (Owner m) A)
    (v : Setup (Owner m) B) (eq : agreesAt p U T)
    (s : Service sz (Owner m × Coord)) (d : Tape n) :
    portion m p a u U s d = portion m p a v T s d := by
  unfold portion
  congr 1
  funext es q
  dsimp only
  split
  · split
    · exact congrArg some (resolver_equal m a u v eq _ _ _)
    rfl
  rfl
#print axioms portion_same
end Services

namespace Services
variable {sz : Sizes} {D K A : Type} {n : ℕ}
variable {U T : Table} {p : Place} {m : Width}
theorem install_equal {B : Type} (a : Owner m → Accepted) (u : Setup (Owner m) A)
    (v : Setup (Owner m) B) (eq : agreesAt p U T) (s : Service sz (Owner m × Coord)) :
    let w := physicalLayout m p
    install w a u (physicalDraw w a u U) s = install w a v (physicalDraw w a v T) s := by
  intro w
  unfold install
  congr 1
  funext es q y
  exact resolver_equal m a u v eq _ _ _
theorem tests_equal {B : Type} (a : Owner m → Accepted) (u : Setup (Owner m) A)
    (v : Setup (Owner m) B) (eq : agreesAt p U T) (s : Service sz (Owner m × Coord))
    (t : Raw sz Bool) (d : Tape n) (j : ℕ) :
    let w := physicalLayout m p
    action w a u (physicalDraw w a u U) s t (gate w) d j =
      action w a v (physicalDraw w a v T) s t (gate w) d j := by
  intro w
  unfold action
  rw [install_equal a u v eq]
#print axioms tests_equal
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
