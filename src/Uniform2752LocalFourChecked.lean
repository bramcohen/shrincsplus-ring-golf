import Uniform2752LocalFourFee
import Uniform2754OrdinaryHistoryProbePickBandsMatrix
import Uniform2754FinalBalance21
import Uniform2754ChainRimBridge
import Uniform2754OrdinaryHistoryProbePickNetTable
import Uniform2754OrdinaryHistoryProbePickMarket
import Uniform2754OrdinaryHistoryProbeSwap
import Uniform2754OrdinaryHistoryEvidenceReplay
import Uniform2754OrdinaryReplayBill
import Uniform2754OrdinaryHistoryOmitWhole
import Uniform2754FinalOccurrence21
import Uniform2754RimArithmeticEndIntervalBridge
import Uniform2754RimArithmeticDefReducedAtoms
import Uniform2754RimArithmeticDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Uniform2754RimArithmeticDefRank
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Inductions
import Uniform2754RimArithmeticScalePool
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Uniform2754RimArithmeticDefCore
import Uniform2754HighSourceRollingSeal
import Uniform2754HighSourceRollingSparseBook
import Uniform2754RimArithmeticEndExact78
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.ModEq
import Uniform2754RimArithmeticDefTwoCore
import Mathlib.Data.List.Sort
import Uniform2754RimArithmeticEndCubicCore
import Uniform2754RimArithmeticDefNormalize
import Mathlib.Algebra.Group.ForwardDiff
import Uniform2754HighSourceOrbitDualRim
import Uniform2754RimArithmeticScaleAdaptivePlain
import Mathlib.Data.Int.Basic
import Uniform2754ChainRimVacant
import Uniform2754ChainRimTariff
import Uniform2752LocalFourPlaced

/-! Statement and proofs; built by the lead before landing.

LocalFour section 4, fourth step: `checked1` is `checked` for the second fee. A calculated row of
panels (`Calculated`, which does not mention the fee) bounds `best1`. `noMenu1` says `best1 = 0`
when no pick exists, since then no label is idle and `fee1` is `unitFee`; `localQuote1` is the
local plan of a block of seats under `fee1`, built from `placed1`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}
open Wide.History2754.Witness.Repeated
open Signed
variable {g : H → Status} {u : ℕ}
variable [DecidableEq D] (d : Fin 4) (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
    (A Z : Chart)
    (h : Clear g r b) (B : Finset Z.D)
    (x : Side (D ⊕ A.D) (↥(Assignment.common r b)) (↥(Assignment.extra r b)) B)
local notation "q0" => Fintype.card H
local notation "n1" => Fintype.card (D ⊕ Chart.D A)
local notation "n2" => Fintype.card (Chart.D Z)


variable (base : ↥(Assignment.common r b) → ℚ)


variable (cs : List Assignment.Block) (w : ℕ)
    (ready : ∀ n : ↥(Assignment.common r b),startsAt u (g n.val) d (base n))
    (pos : ∀ n,0 ≤ base n) (part : Assignment.Partition base (zFlag h) univ cs)
    (fresh0 : ∀ j ∈ Assignment.extra r b,∀ t : Wide.Ticket,
      t.rate u 8 (status g r b j) ≤ (slotUnits w t : ℚ) / 2048)
    (size : Fintype.card H ≤ 28)


end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
