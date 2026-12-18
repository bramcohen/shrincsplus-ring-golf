import Uniform2754TransportBottomDriverOuterPositionCommon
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
namespace Run
def Meets (u v : Run) (n : ℕ) : Prop :=
  ∃ (sz : Sizes) (D H : Type) (a : Service sz D) (b : Service sz H)
    (t : Raw sz Bool) (x : D → Label) (y : H → Label),
    u = ⟨sz,D,a,t,x⟩ ∧ v = ⟨sz,H,b,t,y⟩ ∧
    ∀ i < n, let l : Run := ⟨sz,D,a,t,x⟩; let r : Run := ⟨sz,H,b,t,y⟩
      l.state i = r.state i → compatible a b (l.state i) (l.view i) (r.view i)
theorem same {u v : Run} {n : ℕ} (h : Meets u v n) : u.history n = v.history n := by
  obtain ⟨_,_,_,a,b,t,x,y,rfl,rfl,ok⟩ := h
  exact shared a b t x y n ok
end Run
namespace Adaptive
variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} (ok : P → Finset Table)
    (z : P → (P → Table) → Config) (blank : Table) (d : Tape n)

variable (c : Config) (T : Table) (y : c.Outcome) (h : c.actual T c.fuel y)
def machineView :=
  let w := c.layout
  let m := c.menus T y h
  let u := c.study T y h
  let b := c.cfg T y h
  let d' := physicalDraw w m u T
  Run.mk c.sz (Owner c.m × Coord) (install w m u d' (taped b.1 (gate w) d)) (compile c.pg c.adv c.tp b.2)
    (original (w.build m u))

theorem from_calls (k : P → Prop) (aligned : ∀ p r, (z p r).good = ok p)
    (traces : ∀ r, vector ok r = k → ∃ ref, ∀ p, r p ∈ ok p → ∀ y h, Run.Meets (machineView d (frozen z blank p r) (r p) y h) ref n)
    (distinct : ∀ r, Function.Injective fun p => (frozen z blank p r).pos) :
    (∑ r ∈ fiber (vector ok) k, loss ok z blank d r) / (fiber (vector ok) k).card ≤
      (∑ r ∈ fiber (vector ok) k, ∑ i, price ok z blank d r i) / (fiber (vector ok) k).card := by
  refine from_logs ok z blank d k aligned ?_ distinct
  intro r hr
  obtain ⟨ref,all⟩ := traces r hr
  exact ⟨ref.history n,fun p hp y h => Run.same (all p hp y h)⟩
#print axioms from_calls
end Adaptive
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
