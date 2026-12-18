import Uniform2754ChainWarmProofTraceFrame
import Uniform2754ChainWarmProofTraceCollect
import Uniform2754ChainWarmProofTraceLightBridge
import Uniform2754ChainWarmProofTraceNoRetained
import Uniform2754ChainWarmProofTraceStream
import Uniform2754ChainWarmProofTraceEndTotal
import Uniform2754ChainWarmProofTraceCube16B8
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 340000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse

open WarmCore.Intake (Occupancy)
open WarmCore.Intake
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 65536

open Bulk.Capped (grid validated)
open Light.Stream (Saved)
open LeanBridge (binding)


namespace Frames
open Send
variable {i : Fin 28}

theorem legal (T : Frames i) (s : Marked) (hs : s ∈ live T) :
    Send.admissible (i.val+1) s := by
  have h := (memUniverse s _).mp (mem_filter.mp hs).1
  simp only [Sound,Counts.size] at h
  simp only [Send.admissible,Counts.size]
  omega

theorem payNN (u k q : ℕ) (d : Fin 4) (B C : WarmCore.Cube) (s : Marked) :
    0 ≤ Send.pay u k q d sharedRaw.expand (Send.midPrice B) (Send.endPrice C) s := by
  unfold Send.pay
  apply sum_nonneg
  intro m _
  refine Adjusted.planNonneg _ _ _ (currentPos ..) _ ?_
  intro n t h c z
  split
  · apply sum_nonneg
    intro j _
    apply mul_nonneg
    · unfold Send.midPrice
      positivity
    unfold lastCharge Adjusted.close
    apply sum_nonneg
    intro w _
    unfold Adjusted.lastStep
    refine Adjusted.planNonneg _ _ _ (currentPos ..) _ ?_
    intro a b e f g
    split
    · apply sum_nonneg
      intro v _
      apply mul_nonneg _ (le_max_left ..)
      unfold Send.endPrice
      positivity
    exact le_rfl
  exact le_rfl

def keptMass (T : Frames i) (s : Marked) :=
  ∑ a, RoundedRates.weight i a * (Inverse.weight (T a).values s : ℚ) / ((2^192:ℕ):ℚ)

def withheld (T : Frames i) :=
  ∑ l ∈ range (i.val+2), (∑ a, RoundedRates.weight i a * ((T a).debt.getD l 0 : ℚ) /
    ((2^192:ℕ):ℚ)) * max 0 (rates i (.inr l))

def jointCost (T : Frames i) (d : Fin 4) :=
  ∑ s ∈ live T, keptMass T s * Send.collect (i.val+1) 26 d (Send.midPrice grid.m) s
    (fun e => e.contract (i.val+1) d (Send.endPrice WarmCore.Cube16B8.data))

theorem breakdown (T : Frames i) :
    (table T (rates i)).amount i (2^192) = (∑ d : Fin 4,jointCost T d) + withheld T := by
  unfold Bulk.Capped.Supply.amount
  apply congrArg₂ (· + ·) _ rfl
  unfold jointCost
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  change keptMass T s * max 0 (rates i (.inl s)) = _
  have nn : 0 ≤ rates i (.inl s) := sum_nonneg fun d _ => payNN _ _ _ _ _ _ _
  rw [max_eq_right nn]
  simp only [rates,Bulk.GridInvoice.bill,mul_sum,Send.collectEq _ _ _ _ _ _ _ (legal T s hs)]

theorem assembled (T : Frames i) (hi : 3 ≤ i.val+1) (x : ℚ)
    (hx : (∑ d : Fin 4,jointCost T d) + withheld T ≤ x) :
    Tight.Witness (2^500) i x :=
  finish T hi (rates i) (fun _ _ => le_rfl) (fun _ _ => le_rfl) x ((breakdown T).le.trans hx)

#print axioms assembled
