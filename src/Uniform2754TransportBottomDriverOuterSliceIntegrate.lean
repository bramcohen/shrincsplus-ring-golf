import Uniform2754TransportBottomDriverOuterIntegrate
import Uniform2754TransportBottomDriverOuterSliceWitness
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open Projection _root_.Alias29.TableRun
open _root_.Uniform2754.Compiler.Tape.Outer
namespace Physical

variable {K E : Type} [Fintype E] (ξ : K → Law E) (f : K → Failures) (p : K → E → Basis)
namespace Conditioned
variable (x : K → E → _root_.Uniform2754.Compiler.Tape.Outer.Scene)
variable (Q : ℕ) (a : ∀ k y, PhysicalData (x k) Q y)
def v (k : K) (i : Coin E Q) := (p k i.1.1).value
def distribution (k : K) := draws (ξ k) (x k)
def tables (k : K) := Joint.tablesOf (x k) Q (a k)
def residual (k : K) := Joint.residualMean (ξ k) (x k) Q (a k)

theorem integrate 
    (mainEq : ∀ k e (h : strong (f k)), (x k e).game = (postedMasked (p k e).value (f k) h).game)
    (rareEq : ∀ k e, ¬strong (f k) → ∀ h : usable (f k),
      (x k e).game = Wide.Scan2754.game (Wide.data h) (p k e).value)
    (n : K → Coin E Q → ℕ) (amount gap raw : K → ℝ≥0∞) (side : K → ℚ)
    (decomp : ∀ k, amount k ≤ ENNReal.ofReal (tableCost Q (distribution ξ x) (tables x Q a) k : ℝ) + raw k)
    (debit : ∀ k, ENNReal.ofReal (side k : ℝ) + raw k ≤ gap k)
    (main : ∀ k, strong (f k) → residual ξ x Q a k ≤ side k)
    (rare : ∀ k, ¬strong (f k) → ∀ h : usable (f k),
      residual ξ x Q a k ≤ side k + (Joint.coins (ξ k) (Joint.support (x k)) Q).ev
        (fun i => 1 - (Wide.Scan2754.tries h (v p Q k i).t)^(n k i)))
    (other : ∀ k, ¬usable (f k) → amount k ≤ 1) :
    Comparison f (fun k => Joint.coins (ξ k) (Joint.support (x k)) Q) (v p Q) (fun k => publicDriver (x k) Q)
      n Q amount gap := by
  apply comparison_of_index _ _ _ _ _ _ _ _ (distribution ξ x) (tables x Q a) raw side decomp debit _ _ other
  · intro L hl w k h
    have eq : (fun i => (postedMasked (v p Q k i) (f k) h).game) =
        (fun i => (x k i.1.1).game) := funext fun i => (mainEq k i.1.1 h).symm
    rw [eq]
    exact Joint.groupsOf _ _ _ _ hl w _ (main k h)
  · intro w k ns h
    have eq : (fun i => Wide.Scan2754.game (Wide.data h) (v p Q k i)) =
        (fun i => (x k i.1.1).game) := funext fun i => (rareEq k i.1.1 ns h).symm
    rw [eq]
    exact Joint.groupsOf _ _ _ _ (.inl rfl) w _ (rare k ns h)
#print axioms integrate
end Conditioned

end Physical
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754

