import Uniform2754TransportBottomDriverOuterSliceIndex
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
open Channel

variable {E : Type} [Fintype E] (ξ : Law E) (x : E → Scene) (Q : ℕ)
    (a : ∀ y, PhysicalData x Q y)
def tablesOf (y : InputAt E) : Model Q where
  cfg := sampled x Q y
  sk := (a y).sk
  oracle := (a y).oracle
  reward := (a y).reward
  rest := (sampled x Q y).residual Q (detected x Q y) (a y).fee
  remaining := (a y).remaining
  mass := (sampled x Q y).good.card
  covers := le_rfl
theorem exact_fee : otherPart (tablesOf x Q a) (detected x Q) = fun y => (a y).fee := by
  funext y T t
  exact (sampled x Q y).residual_exact Q (detected x Q y) (a y).fee T t
def support (e : E) := (x e).z.good
def residualMean := meanOf (draws ξ x) (tablesOf x Q a) (fun y => (a y).fee)
theorem groupsOf {L : ℕ} (perm : permitted (Q-2) L) (w : Row)
    (side : ℚ) (paid : residualMean ξ x Q a ≤ side) :
    Nonempty (Strong2754.Split.IndexGroups (coins ξ (support x) Q) (fun z => (x z.1.1).game)
      (publicDriver x Q) Q L w (draws ξ x) (tablesOf x Q a) side) := by
  let block := fun j : E × Table => (x j.1).pack (Q-2) j.2 L w perm
  refine ⟨groups ξ (fun e => (x e).supply) (fun e r H => (e,r,H)) (tablesOf x Q a)
    block (support x) (detected x Q) _ _ side ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro i
    simp only [tablesOf]
  · intro e r H
    rfl
  · intro j
    exact congrArg (fun g => (config g).r0Dist) ((x j.1).game_eq (Q-2) j.2 L w perm)
  · intro j
    exact (x j.1).dist_eq (Q-2) j.2 L w perm
  · intro j t
    exact ((x j.1).game_eq (Q-2) j.2 L w perm).symm
  · intro j t
    exact (x j.1).driver_eq (Q-2) j.2 L w perm t
  · intro e r H T ht
    simp only [tablesOf,sampled,detected,block] at ht ⊢
    constructor
    · apply Scene.covered
      simp only [Config.good,Scene.useAt,Scene.capped,successes,mem_filter,mem_univ,true_and] at ht ⊢
      exact ht
    · exact fun t => ((x e).hit_iff (Q-2) T L w perm r H t).mp
  · rw [exact_fee]
    exact paid
#print axioms groupsOf


end Joint
end Outer
end
end Uniform2754.Compiler.Tape
