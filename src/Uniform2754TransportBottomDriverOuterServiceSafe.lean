import Uniform2754TransportBottomDriverOuterServicePatch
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
variable {sz : Sizes} {n : ℕ} {A B : Type} {m : Width} {p : Place}
    (a c : Owner m → Accepted) (u : Setup (Owner m) A) (v : Setup (Owner m) B)
    (T U : Table) (s : Service sz (Owner m × Coord)) (d : Tape n)
theorem portion_safe (matchA : MatchSlots a c)
    (sel : let w := physicalLayout m p; original (w.build c v) = original (w.build a u))
    (safe : AgreesOff (physicalLayout m p) T U a u) :
    portion m p a u T s d = portion m p c v U s d := by
  let w := physicalLayout m p
  dsimp only at sel
  have ret : Retained w c v U (physicalDraw w a u T) := by
    intro o ho mid
    have seen := (examined_same a c matchA o).mpr ho
    have eq : (w.build c v).cell (original (w.build c v)) (w.read o) =
        (w.build a u).cell (original (w.build a u)) (w.read o) := by
      rw [sel]
      exact Fin.ext (mid_keys w a c u v matchA _ o seen mid).symm
    rw [eq,safe _ (fun h => h.2 _ (.inl ⟨o,seen,rfl⟩) rfl)]
    rfl
  have view (es : History sz) (o : Option Message) :
      localView m p a u s es o = localView m p c v s es o := by
    unfold localView
    rw [sel]
  unfold portion
  congr 1
  · funext es q
    dsimp only
    split
    · split
      · rw [view,resolve_same w a c u v matchA]
        exact congrArg some (same_resolver w c v U (physicalDraw w a u T) ret _
          (public_forward s.grant es) _ _)
      rfl
    rfl
  funext es msg
  rw [view]
#print axioms portion_safe
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
