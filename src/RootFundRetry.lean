import RootFundOne
import KeyPrior
import AllRows
import RetryBudget
import RootFitsRetry
import RootCountScan
namespace Short2755.Primary.RootGame.CellChoice.Build
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track
open Alt131.Bucket Distinct ShrincsGolfCandidate.CodeW Placement.Decode
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv)
open Counter92 (shared sharedCount observe goodDigest Salt)
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ind detGame detBad)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
open scoped Classical
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ev_const probEvent_eq_ev_ind ind_of ind_of_not)
variable {K Msg : Type} [DecidableEq Msg] (keys : ProbComp K)
 (F : K → Frozen) (q : ℕ) (oth : K → ProbComp Bool) (adv : K → Adv Salt Msg Digest)
def allowanceAt (q : ℕ) : ℚ := if 100 ≤ q then Prefix.ceiling q else q*(99/100/2^127)
theorem allowancePos (q : ℕ) : 0 ≤ allowanceAt q := by
 unfold allowanceAt
 split
 next h => exact Prefix.ceilingPos q h
 next => positivity
end
end Short2755.Primary.RootGame.CellChoice.Build
