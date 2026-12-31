import RootFundLimit
import RootCountSingle
import RootEarlyBind
import RootFitsModel
import RootFitsLayout
import RootGate
import Mathlib
import RootPrefixGeometry
import PrefixMean
import PrefixCap
import SeventeenCap
import TrioEarlyPool
import TrioEarlySites
import TrioSites
import ByOwner
import RootJoint
import RootAssembleLift
import RootDecode
import TrioPath
import TrioKnots
import TrioExchange
import TrioJointEvent
import TrioGrouped
import FullGuard
import PairNumbers
import PairUse
import TrioWindowRate
import TraceLabel
import BillRoll
import AliasPaid
import BlockKernel
import LaneKey
import StageAlphabet
import SingleWord
import TinyPlan
import SiblingLift
import TerminalBridge
import FlowKeys
import FlowMap
import FlowPrices
import SeamMini
import Mathlib.Algebra.Polynomial.Roots
import RootEarlyBatch
import RootEarlyDraw
import BuildTrial
import RootGameCompare
import RootFundCore
import KeyPrior
import AllRows
import RetryBudget
import RootFitsRetry
import RootCountTilt
import RootOfferScan
namespace Short2755.Primary.RootGame.CellChoice.Build
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track
open Alt131.Bucket Distinct ShrincsGolfCandidate.CodeW Placement.Decode
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv)
open Counter92 (Salt)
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
