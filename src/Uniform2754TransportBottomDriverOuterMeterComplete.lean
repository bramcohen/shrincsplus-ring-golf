import Uniform2754TransportBottomDriverOuterMeterFamily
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

namespace JointServices
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Family)
variable {K E : Type} [Fintype E] (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.Basis) (Q : ℕ) (a : K → Family E Q)
def families := fun k => (a k).audit
def basisValue := fun k e => (p k e).value
variable (n : K → Coin E Q → ℕ) (amount gap raw : K → ℝ≥0∞) (side : K → ℚ)
theorem complete
    (games : ∀ k e, (a k).game e = ((p k e).scene (fail k)).game)
    (decomp : ∀ k, amount k ≤ ENNReal.ofReal (bills ξ Q (families Q a) k : ℝ) + raw k)
    (debit : ∀ k, ENNReal.ofReal (side k : ℝ) + raw k ≤ gap k)
    (main : ∀ k, strong (fail k) → residual ξ Q (families Q a) k ≤ side k)
    (rare : ∀ k, ¬strong (fail k) → ∀ h : usable (fail k),
      residual ξ Q (families Q a) k ≤ side k + (law ξ Q k).ev (fun j =>
          1 - (Wide.Scan2754.tries h (values (basisValue p) Q k j).t)^(n k j)))
    (other : ∀ k, ¬usable (fail k) → amount k ≤ 1) :
    Comparison fail (law ξ Q) (values (basisValue p) Q) (driver Q (families Q a)) n Q amount gap := by
  refine compare ξ fail (basisValue p) Q (families Q a) n amount gap raw side decomp debit ?_ ?_ other
  · intro L perm k h
    refine ⟨?_,main k h⟩
    have eq : (fun e => (postedMasked (basisValue p k e) (fail k) h).game) = (a k).game :=
      funext fun e => ((games k e).trans ((p k e).main_game _ h)).symm
    rw [eq]
    exact (a k).rated L perm
  intro k ns h
  refine ⟨?_,rare k ns h⟩
  have eq : (fun e => Wide.Scan2754.game (Wide.data h) (basisValue p k e)) = (a k).game :=
    funext fun e => ((games k e).trans ((p k e).rare_game _ ns h)).symm
  rw [eq]
  exact (a k).rated _ (.inl rfl)
#print axioms complete
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
