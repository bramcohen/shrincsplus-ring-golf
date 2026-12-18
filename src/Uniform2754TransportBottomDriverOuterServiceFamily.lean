import Uniform2754TransportBottomDriverOuterServiceSpec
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
theorem dropped (p : Place) (x y : Panel sz) (h : ∀ q, q ≠ p → x q = y q) :
    omitRow x p = omitRow y p := by
  funext q
  by_cases e : q = p
  · subst q; simp only [omitRow,Function.update_self]
  simp only [omitRow,Function.update_of_ne e,h q e]
variable (c : Common sz) (ss : Place → Spec sz) (d : Tape n)
def assemble (r : Place → Table) : Panel sz := fun p => entry c (ss p) p (r p) d
def family (p : Place) (r : Place → Table) := mounted c (ss p) p (assemble c ss d r)
def bits (p : Place) := (core c (ss p) p).good
theorem fitting (p : Place) (r : Place → Table) :
    (family c ss d p r).good = bits c ss p := by rfl
theorem freeze (p : Place) (r : Place → Table) (b : Table) :
    Adaptive.frozen (family c ss d) b p r = family c ss d p r := by
  have h : omitRow (assemble c ss d (Function.update r p b)) p = omitRow (assemble c ss d r) p := by
    apply dropped
    intro q hq
    simp only [assemble,Function.update_of_ne hq]
  simp only [Adaptive.frozen,family,mounted,suppliedService,h]
def commonRun (r : Place → Table) :=
  (joined c.fallback c.choice (assemble c ss d r)).driver c.tree
theorem supplied (r : Place → Table) (b : Table) (p : Place) :
    let cfg := Adaptive.frozen (family c ss d) b p r
    ∀ y h, Run.Meets (Adaptive.machineView d cfg (r p) y h) (commonRun c ss d r) n := by
  rw [freeze]
  exact serves c (ss p) p (r p) d _ rfl
#print axioms supplied
theorem global_rate (b : Table) (k : Place → Prop) :
    let g := family c ss d
    let ok := bits c ss
    let S := fiber (vector ok) k
    (∑ r ∈ S, Adaptive.loss ok g b d r) / S.card ≤
      (∑ r ∈ S, ∑ i, Adaptive.price ok g b d r i) / S.card := by
  refine Adaptive.from_calls (bits c ss) (family c ss d) b d k (fitting c ss d) ?_ ?_
  · intro r _
    exact ⟨commonRun c ss d r,fun p _ => supplied c ss d r b p⟩
  intro r p q h
  exact h
#print axioms global_rate
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
