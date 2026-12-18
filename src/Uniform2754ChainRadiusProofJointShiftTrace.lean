import Uniform2754ChainRadiusProofJointShiftLinkWild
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
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
