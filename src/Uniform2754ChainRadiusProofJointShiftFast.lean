import Uniform2754ChainRadiusProofJointShiftTrace
import Uniform2754ChainRadiusProofJointShiftEmpty
import Uniform2754ChainRadiusProofJointShiftZeroRow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ


theorem noStart (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) :
    naturalDeck R i q d 0 (origin 0) = 0 := by
  have e : Paired.Duty.start (origin 0) = Paired.Duty.Numeric.blank := rfl
  simp only [naturalDeck,deckFee,show (0:Fin 11).val = 0 from rfl,show ¬(0:ℕ)=7 by decide,
    if_false,Paired.Duty.Numeric.earlyFee,e,Paired.Duty.Numeric.emptyAdvance,Nat.cast_zero,zero_div]

theorem emptyGone (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (hq : q ≤ 28) :
    emptyTerm (Event.width i) q (lanes shelf (2^500) (Event.width i)) (naturalDeck R i q d) = 0 := by
  have e : origin 0 = initialMark 0 := rfl
  unfold emptyTerm
  rw [e,emptyEvent _ _ hq,←e,noStart,mul_zero,zero_div]

def tracePrice (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (G : MaxEvt)
    (V : RoundedRates.Prices) (K : PolicyRow) :=
  ledgerSum (naturalDeck R i q d) G (Fast.table V (Event.width i) q (2^192) K) 7

theorem reuseBound (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (hq : q ≤ 28)
    (G : MaxEvt) (gp : ∀ b l,0 ≤ G b l)
    (upper : ∀ b s,Sound s q → naturalDeck R i q d b s ≤ G b s.base.lit)
    (V : RoundedRates.Prices) (safe : RoundedRates.Safe V (2^500)) (K : PolicyRow) :
    collect (Event.width i) q (lanes shelf (2^500) (Event.width i))
      (naturalDeck R i q d) 7 (beginWalk (Event.width i) q) ≤ tracePrice R i q d G V K := by
  let u := Event.width i
  have hu : Width u := by unfold u; fin_cases i <;> unfold Width <;> decide
  have acc := ledger allRanks HistU16B8N1.checked (unit:=2^500) (by positivity) u q hq
  let U := Machine.gate q (Limit.limit K)
  have ep (b : Fin 11) (s : Marked) : 0 ≤ naturalDeck R i q d b s :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [collectEq _ _ _ _ _ (beginAdds _ _)]
  refine (initialPrice hu acc gp upper U).trans ?_
  unfold u
  rw [emptyGone _ _ _ _ hq,zero_add]
  exact tally hu acc gp ep upper (Fast.table V u q (2^192) K) U
    (fun p _ => linear _ _ _ _ _ p) (Fast.propagate V safe K hu hq (by positivity)) 7 le_rfl
#print axioms reuseBound
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
