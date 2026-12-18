import Uniform2754TransportBottomDriverOuterMeterTrim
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
attribute [local irreducible] frame opening
variable {Q : ℕ} {x : Table → Network} {g : DigGame} {r : Starts} {H : DigTab}
def adjusted (v : Network) (Q : ℕ) (g : DigGame) (r : Starts) (H : DigTab)
    (fee : Table → Tape (Q-2) → ℚ) (tag : Table → Tape (Q-2) → Prop) :=
  net (v.observed Q g r H) (v.cells g r H) Q (fun T d => max 0 (fee T d)) tag Network.baseTable
namespace Trial
variable (t : Trial Q x g r H)
def actualSide (T : Table) := adjusted (x T) Q g r H t.fee t.tag T
theorem combined_nn (T : Table) : 0 ≤ t.actualSide T + t.due T := by
  let v := x T
  let c := v.observed Q g r H
  let ss := v.cells g r H
  let b := Network.baseTable
  unfold actualSide adjusted net due Network.due
  rw [←RootGame.add]
  apply mean_nn
  intro d
  have high : loss c ss d b T ≤ 1 := by unfold loss Adaptive.loss; split <;> decide
  have lo := premium_nn T Q d c ss t.tag
  have nn : 0 ≤ ∑ i, price c ss d b T i := sum_nonneg (fun i _ => nonnegative T Q d c ss b i)
  have cap : excess c ss Q T d t.tag b ≤ premium c ss Q T d t.tag :=
    max_le lo (by linarith only [high])
  change 0 ≤ remaining c ss Q T d (fun U e => max 0 (t.fee U e)) t.tag b + bill c ss Q T d t.tag b
  unfold remaining bill
  split
  · linarith only [cap,nn]
  linarith only [cap,nn,le_max_left (0:ℚ) (t.fee T d)]
theorem no_larger (T : Table) (nn : ∀ d, 0 ≤ t.fee T d) :
    t.actualSide T ≤ feeMean Q t.fee T := by
  apply RootGame.mono
  intro d
  exact (cheaper _ _ Q T d (fun U e => max 0 (t.fee U e)) t.tag Network.baseTable (le_max_left _ _)).trans
    (max_eq_right (nn d)).le
#print axioms combined_nn
#print axioms no_larger
end Trial
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
