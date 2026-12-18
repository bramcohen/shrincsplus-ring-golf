import Uniform2754TransportBottomDriverOuterMeterSavings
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
namespace Services.Family
variable {E : Type} [Fintype E] {Q : ℕ} (a : Family E Q) (ξ : Law E)
def actual := mean ξ a.audit.supply a.audit.emit
  (fun i => (a.trial i.1 i.2.1 i.2.2).actualSide)
theorem pays (L : ℕ) (w : Windows.Row) (perm : permitted (Q-2) L) :
    a.audit.amount ξ ≤ (Outer.coins ξ Q).ev (line a.audit.block a.game Q L w) + a.actual ξ := by
  refine le_trans (b := mean ξ a.audit.supply a.audit.emit a.audit.main + a.actual ξ) ?_
    (add_le_add (line_cost ξ _ _ _ _ _ _ w _ (a.rated L perm)) le_rfl)
  unfold Audit.amount actual mean
  rw [←RootGame.add]
  exact RootGame.mono _ (fun i => (a.trial i.1 i.2.1 i.2.2).lower_cost)
theorem no_increase (nn : ∀ e r H U d, 0 ≤ (a.trial e r H).fee U d) :
    a.actual ξ ≤ a.audit.fee ξ := by
  apply RootGame.mono
  intro i
  apply RootGame.mono
  intro U
  exact (a.trial i.1 i.2.1 i.2.2).no_larger U (nn _ _ _ _)
#print axioms pays
#print axioms no_increase
end Services.Family
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
