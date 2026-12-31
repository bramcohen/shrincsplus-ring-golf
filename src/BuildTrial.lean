import KeyPrior
import FullGuard
import RootGate
import Mathlib
import PairNumbers
import PairUse
import TrioWindowRate
import TrioSites
import ByOwner
import RootPrefixGeometry
import RootJoint
import RootAssembleLift
import RootFitsModel
import RootFitsLayout
import RootEarlyBind
import RootCountSingle
import RootDecode
import TrioPath
import TrioKnots
import TrioExchange
import TrioJointEvent
import TrioGrouped
import TraceLabel
import BillRoll
import AliasPaid
import BlockKernel
import LaneKey
import StageAlphabet
import TrioEarlyPool
import TrioEarlySites
import SingleWord
import TinyPlan
import SiblingLift
import TerminalBridge
import FlowKeys
import FlowMap
import FlowPrices
import SeamMini
import Mathlib.Algebra.Polynomial.Roots
namespace Short2755.Primary.RootGame.CellChoice
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000
namespace Build
variable {I J : Type} [Fintype I] [Fintype J] {q : ℕ}
 {μ : Law I} (x : J → I → ℚ) (z : ℚ) (other : I → ℚ)
omit [Fintype I] in
structure Costs (μ : Law I) where
 weak : I → ℚ
 dead : I → ℚ
 early : I → ℚ
 weakMean : μ.ev weak ≤ 3*Alt131.c/2^24
 deadMean : μ.ev dead ≤ 1/2^160
variable (hz : 0 ≤ z) (ho : ∀ i, 0 ≤ other i) (c : FactorialCount μ q) (d : Costs μ)
end Build
end
end Short2755.Primary.RootGame.CellChoice
