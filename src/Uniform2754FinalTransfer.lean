import Uniform2754FinalRoutes
import Uniform2754FinalUsable
import Alias29ColumnLift
import Alias29ColumnKeyLaws
import Uniform2754FinalPostedMixed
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
open Final2754 Reentry.Ledger2754.ClosedHigh Contacts
variable {Msg K : Type} [Fintype Msg] [DecidableEq Msg]
  (keys : ProbComp K) (fail : K → Failures) (u : K → Input) (adv : K → Adv Salt Msg Answer)
  (Q : ℕ) (n : K → ℕ) (actual : ℝ≥0∞)

local notation "P" => postedPaid fail u adv Q n

variable (amount gap : K → ℝ≥0∞)
structure Compared (k : K) where
  bounded : amount k ≤ 1
  main : ∀ h : strong (fail k), ∀ m, Stopped.permitted (Q-2) m → ∀ w : Row,
    Stopped.Comparison (postedMasked (u k) (fail k) h).game (adv k) (Q-2) m w
      (amount k - gap k)
  rare : ¬strong (fail k) → ∀ h : usable (fail k), ∀ m, Stopped.permitted (Q-2) m → ∀ w : Row,
    Stopped.Comparison (Wide.Scan2754.game (Wide.data h) (u k)) (adv k) (Q-2) m w
      (amount k - gap k - ENNReal.ofReal ((1-(Wide.Scan2754.tries h (u k).t)^(n k) : ℚ):ℝ))

theorem perKey (k : K) (c : Compared fail u adv Q n amount gap k) :
    amount k ≤ P k + gap k := by
  apply tsub_le_iff_right.mp
  rw [postedPaid,postedTotal]
  split
  next h => exact Stopped.compare _ _ _ (c.main h)
  next no =>
    split
    next h => exact tsub_le_iff_right.mp (Stopped.compare _ _ _ (c.rare no h))
    · exact (tsub_le_self).trans c.bounded

theorem averaged (c : ∀ k, Compared fail u adv Q n amount gap k)
    (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ)) :
    expectedValue keys amount ≤ expectedValue keys P + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ) := by
  refine le_trans ?_ (add_le_add le_rfl loss)
  rw [←expectedValue_add]
  exact expectedValue_mono keys (fun k => perKey _ _ _ _ _ _ _ k (c k))
#print axioms averaged
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
