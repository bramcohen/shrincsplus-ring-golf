import Uniform2754TransportBottomDriverOuterServiceRows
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
variable {U T : Table} {p : Place}
def localPart (z : Config) (d : Tape n) (T : Table) (y : z.Outcome) (h : z.actual T z.fuel y) :=
  portion z.m z.pos (z.menus T y h) (z.study T y h) T (z.cfg T y h).1 d
theorem sync (z : Config) (d : Tape n) {y : z.Outcome} (u : z.actual U z.fuel y) (v : z.actual T z.fuel y)
    (eq : agreesAt z.pos U T) (ext : ∀ k, ¬LocalKey k → U k = T k) :
    localPart z d U y u = localPart z d T y v := by
  have me : z.menus U y u = z.menus T y v := menus_same eq ext u v
  have ce := cfg_sync z u v ext me
  have transfer {B : Type} (a b : Owner z.m → Accepted) (g f : Service z.sz (Owner z.m × Coord))
      (l j : Setup (Owner z.m) B) (e : a = b) (s : g = f) :
      portion z.m z.pos a l U g d = portion z.m z.pos b j T f d := by
    subst b f
    exact portion_same _ _ _ eq _ _
  exact transfer (z.menus U y u) (z.menus T y v) (z.cfg U y u).1 (z.cfg T y v).1 (z.study U y u) (z.study T y v) me (congrArg Prod.fst ce)
#print axioms sync
end Services
namespace Services
variable {sz : Sizes} {D K A : Type} {n : ℕ}
variable {U T : Table} {p : Place}
variable (c : Common sz) (s : Spec sz) (d : Tape n)
theorem entry_same (eq : agreesAt p U T)
    (ext : ∀ k, ¬LocalKey k → U k = T k)
    (same : ∀ y, (core c s p).actual U s.fuel y ↔ (core c s p).actual T s.fuel y) :
    entry c s p U d = entry c s p T d := by
  by_cases h : ∃ y, (core c s p).actual U s.fuel y
  · obtain ⟨y,hy⟩ := h
    have ht := (same y).mp hy
    rw [recorded c s p U d y hy,recorded c s p T d y ht]
    exact congrArg some (sync (core c s p) d hy ht eq ext)
  have h' := mt (exists_congr same).mpr h
  rw [entry,entry,dif_neg h,dif_neg h']
#print axioms entry_same
end Services

end Joint
end Outer
end
end Uniform2754.Compiler.Tape
