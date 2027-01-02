import Uniform2754ChainRadiusProofJointShiftLinkWild
import Uniform2754ChainRadiusProofJointShiftWild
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
section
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


theorem readLinear (q d t : ℕ) (S : Machine.State) (h : S.valid q) :
    LinearAt q (S.read q d t) := by
  intro f g k le
  simp only [Machine.State.read,Pi.add_apply,rowMass,wild]
  rw [add_add_add_comm,←sum_add_distrib,←sum_add_distrib]
  apply add_le_add
  · refine sum_le_sum fun s hs => ?_
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (le (.inl s) (h s hs)) (by positivity)
  refine sum_le_sum fun l _ => ?_
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (le (.inr l) trivial) (by positivity)

def origin (l : ℕ) : Marked := ⟨⟨l,0,0,0⟩,0,0,0⟩
theorem rootValid {q l : ℕ} (h : l ≤ q) : Sound (origin l) q := by
  simp [origin,Sound,Counts.size,h]

theorem markedChoice {q : ℕ} (K : PolicyRow) (l : ℕ) (h : l ≤ q) :
    Forward.Safe q (chooseRow K 7 (origin l)) := by
  unfold chooseRow
  split
  · exact rootValid h
  trivial

theorem seedLinear (q u : ℕ) (K : PolicyRow) :
    LinearAt q (seed u q K) := by
  intro f g k h
  unfold seed rootMix
  rw [←add_div,←sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro j hj
  rw [←mul_add,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  dsimp only
  split
  · simp
  exact h _ (markedChoice K _ (Nat.lt_succ_iff.mp (mem_range.mp hj)))

theorem linear (q u scale : ℕ) (V : RoundedRates.Prices) (K : PolicyRow)
    (p : ℕ) : LinearAt q (Fast.table V u q scale K p) := by
  unfold Fast.table
  split
  · exact seedLinear _ _ _ 
  exact readLinear _ _ _ _ (Fast.valid _ _ _ _ _ _)

variable {q u : ℕ} {A : PairCharges} {D : EndCharges} {E : Evt} {G : MaxEvt}

def emptyTerm (u q : ℕ) (A : PairCharges) (E : Evt) :=
  ((u-1:ℕ):ℚ)^q * singleCost u q A E 7 (origin 0) / (u:ℚ)^q

theorem initialPrice (hu : Width u) (h : Accounts u q A D)
    (gp : ∀ b l,0 ≤ G b l)
    (upper : ∀ b s,Sound s q → E b s ≤ G b s.base.lit) (K : PolicyRow) :
    beginWalk u q (singleCost u q A E 7) ≤ emptyTerm u q A E +
      seed u q K (atDue u q A E G 7) := by
  unfold beginWalk emptyTerm seed rootMix
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sum_range_succ',sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.cast_one,tsub_zero,one_mul,if_true,mul_zero,add_zero,
    Nat.succ_ne_zero,if_false]
  rw [add_comm]
  refine add_le_add le_rfl (sum_le_sum fun j hj => ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold chooseRow
  split
  · exact le_rfl
  exact wildBound hu h gp upper 7 _ (rootValid (mem_range.mp hj))

#print axioms initialPrice
end Reuse
end

section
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


theorem noRate (u : ℕ) (z : Bool) :
    lanes shelf (2^500) u 0 ∅ 0 0 0 0 z = 0 := by
  have e := priceEq shelf (2^500) u 6 ⟨0,0,0,0,0,0,0⟩ z 0
  rw [RootRates.paid _ _ _ _ (by decide) (by decide)] at e
  refine e.symm.trans ?_
  have a : wordLimb (RootRates.digits 0 z) 0 = 0 := by cases z <;> decide
  rw [a,Nat.cast_zero,zero_div]

theorem emptyEvent (u q : ℕ) (hq : q ≤ 28) (E : Evt) :
    singleCost u q (lanes shelf (2^500) u) E 7 (initialMark 0) = E 0 (initialMark 0) := by
  rw [show (7:ℕ)=6+1 by decide,singleCost]
  change pairedStep (initialMark 0) q 26 (current u 0)
    (lanes shelf (2^500) u 0 ∅ 0) _ + E 0 (initialMark 0) = _
  rw [add_eq_right]
  unfold pairedStep
  rw [rootHead]
  · simp only [initialMark,if_pos (by decide : 0 < 26),Nat.add_zero,Nat.zero_add,sum_range_one,noRate,zero_mul,zero_add]
  intro n hn fit
  split
  · apply sum_eq_zero
    intro j hj
    change j ∈ range (0+n+1) at hj
    rw [mem_range] at hj
    rw [Narrow.Root.noRootArrivals _ _ 0 n 0 j ∅ false (by omega) hn (by omega) (by omega),
      Narrow.Root.noRootArrivals _ _ 0 n 0 j ∅ true (by omega) hn (by omega) (by omega)]
    simp
  exact rfl
#print axioms emptyEvent
end Reuse
end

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
