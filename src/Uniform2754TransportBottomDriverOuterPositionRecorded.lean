import Uniform2754TransportBottomDriverOuterPositionLog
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
namespace Adaptive
variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} (ok : P → Finset Table)
    (z : P → (P → Table) → Config) (blank : Table) (d : Tape n)

variable (c : Config) (T : Table) (y : c.Outcome) (h : c.actual T c.fuel y)
def completed :=
  let w := c.layout
  let m := c.menus T y h
  let u := c.study T y h
  let b := c.cfg T y h
  let d' := physicalDraw w m u T
  record (install w m u d' (taped b.1 (gate w) d)) (compile c.pg c.adv c.tp b.2)
    (original (w.build m u)) n
theorem recorded (i : Fin n) (a : ℕ) (paid : probe d c T i a) :
    ∃ y, ∃ h : c.actual T c.fuel y, (completed d c T y h)[i.val]? = some a := by
  obtain ⟨y,h,live,eq⟩ := paid
  refine ⟨y,h,?_⟩
  have good : a ≠ 2^512 := by
    intro bad
    unfold Action.live at live
    rw [eq,bad] at live
    exact silent _ _ _ live
  rw [←eq] at good ⊢
  unfold completed
  exact address_of _ _ _ _ _ i.isLt good
theorem synchronized (r : P → Table) (log : List ℕ)
    (all : ∀ p, r p ∈ ok p → ∀ y h, completed d (frozen z blank p r) (r p) y h = log) :
    SameTrace ok z blank d r (fun i => (log[i.val]?).getD (2^512)) := by
  intro p hp i a ha
  obtain ⟨y,h,eq⟩ := recorded _ _ _ _ _ ha
  rw [all p hp y h] at eq
  simp only [eq,Option.getD_some]
#print axioms synchronized
theorem from_logs (k : P → Prop) (aligned : ∀ p r, (z p r).good = ok p)
    (traces : ∀ r, vector ok r = k → ∃ log, ∀ p, r p ∈ ok p → ∀ y h, completed d (frozen z blank p r) (r p) y h = log)
    (distinct : ∀ r, Function.Injective fun p => (frozen z blank p r).pos) :
    (∑ r ∈ fiber (vector ok) k, loss ok z blank d r) / (fiber (vector ok) k).card ≤
      (∑ r ∈ fiber (vector ok) k, ∑ i, price ok z blank d r i) / (fiber (vector ok) k).card := by
  refine adaptive_mean ok z blank d k aligned ?_ distinct
  intro r h
  obtain ⟨log,all⟩ := traces r h
  exact ⟨_,synchronized ok z blank d r log all⟩
#print axioms from_logs
end Adaptive
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
