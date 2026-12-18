import Uniform2754TransportBottomDriverOuterMeterFlow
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
open Channel
variable {sz : Sizes} {K : Type} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

variable (f : Feed sz) (δ : Dig) (r : Starts) (H : DigTab) (z : Common sz) (tt : Place → Spec sz)
structure Routed : Prop where
  tree : c.tree = z.tree
  targets : atQuery c ss U = atQuery z tt U
  ordinary : ∀ es q, frame q = none → (response c ss U d).read es q = (response z tt U d).read es q
  framed : ∀ es q j, frame q = some j → f.digest es q (H j) = (response z tt U d).read es q
  issue : ∀ es m, f.issue es m (opening δ r H m) = (response z tt U d).sign es m
def service := (channel c ss U d f).responding frame H (opening δ r H)
def driven : Run := ⟨sz,Empty × Coord,service c ss U d f δ r H,c.tree,zeroLabel⟩
variable (route : Routed c ss U d f δ r H z tt)
include route in
theorem aligned_at (s : Session sz) (x : View (Empty × Coord)) (y : View Empty) :
    Run.compatible (service c ss U d f δ r H) (response z tt U d).plain s x y := by
  rcases s with ⟨pg,es⟩
  cases pg with
  | done => trivial
  | sign m _ => exact route.issue es m
  | ask q _ =>
    intro _
    simp only [service,responding,selected]
    cases e : frame q with
    | none => exact route.ordinary es q e
    | some j => exact route.framed es q j e
include route in
theorem runs (i : ℕ) :
    (driven c ss U d f δ r H).state i = snapshot z tt U d i := by
  induction i with
  | zero => exact congrArg (fun t : Raw sz Bool => (t,([] : History sz))) route.tree
  | succ i ih =>
    unfold snapshot at ih ⊢
    rw [Run.next,Run.next,ih]
    exact Run.next_eq _ _ _ _ _ (aligned_at c ss U d f δ r H z tt route _ _ _)
#print axioms runs
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
