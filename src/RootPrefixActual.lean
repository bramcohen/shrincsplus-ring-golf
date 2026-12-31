import RootPrefixCharge
import HighPayload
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
import RootPrefixReal
import HighBandsReal
import PrefixMarkShort
import PrefixMarkRegular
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

variable {K Msg : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (ν : Law K) (a : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (a k))
    (w : Row) (q : ℕ) (oth : K → ProbComp Bool) (adv : K → Adv Salt Msg Digest)

local notation "A" => (fun k => Counter92.oracleAcc (F k))
local notation "D" => (fun k => goodDigest (F k) (o k))
local notation "μ" => shared ν a F o w (2^26) q A D oth adv
local notation "c" => sharedCount ν a F o w (2^26) q A D oth adv
local notation "π" => observe w (2^26) q A D oth adv (fun k => Counter92.decode (F k))
local notation "xs" => Assemble.pull (score (layout ν a)) π
local notation "I" => Index92 a F o w q oth adv
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Xk)
open scoped Classical
local notation "κ" => Counter92.key ν a F o w
local notation "T₀" => (fun k => Counter92.tapeSample (2^26) ((A) k) ((D) k)
  (oth k) (adv k) q (2^40) w.cap)

def flag (i : I) (j : ℕ) : Prop :=
  Xk (Counter92.physical (Counter92.decode (F i.1)))
    ((((T₀) i.1).out i.2).1.take q) (((T₀) i.1).out i.2).2.1 j
local notation "B" => flag a F o w q oth adv



end
end Short2755.Primary.RootGame.CellChoice.Build
