import Uniform2754OrderedPrefixCohort
import Uniform2754OrderedPrefixLanes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

namespace OrderedPrefix

variable {H : ℕ}

/-- U consists of the ordinary owners still available after choosing centers
and markers. Each owner has one cohort rate for A/B/C, and the common rate
for D. Owners outside U keep their individual fees. -/
def available (U : Finset (Fin H)) (v : Fin H → ℚ) (r : Fin H → Fees)
    (i : Fin H) (l : Lane) :=
  if i ∈ U then v i * abcFee l + dFee l else r i l

def chosen (U X : Finset (Fin H)) (r : Fin H → Fees) (i : Fin H) : Fees :=
  if i ∈ U then if i ∈ X then abcFee else dFee else r i

theorem available_eq (U : Finset (Fin H)) (v : Fin H → ℚ) (r : Fin H → Fees)
    (a : Lanes H) :
    (∏ i, available U v r i (a i)) =
      ∑ X ∈ U.powerset, (∏ i ∈ X, v i) * ∏ i, chosen U X r i (a i) := by
  rw [←prod_sdiff (subset_univ U)]
  have active : (∏ i ∈ U, available U v r i (a i)) =
      ∏ i ∈ U, (v i * abcFee (a i) + dFee (a i)) :=
    prod_congr rfl fun i hi => if_pos hi
  rw [active,prod_add,mul_sum]
  refine sum_congr rfl fun X hx => ?_
  have sub := mem_powerset.mp hx
  have other : (∏ i ∈ univ \ U, available U v r i (a i)) =
      ∏ i ∈ univ \ U, chosen U X r i (a i) := by
    refine prod_congr rfl fun i hi => ?_
    simp [available,chosen,(mem_sdiff.mp hi).2]
  have idle : (∏ i ∈ U \ X, chosen U X r i (a i)) = ∏ i ∈ U \ X, dFee (a i) := by
    refine prod_congr rfl fun i hi => ?_
    simp [chosen,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2]
  have used : (∏ i ∈ X, chosen U X r i (a i)) = ∏ i ∈ X, abcFee (a i) := by
    refine prod_congr rfl fun i hi => ?_
    simp [chosen,sub hi,hi]
  rw [other,←prod_sdiff (subset_univ U),
    ←prod_sdiff sub,idle,used,prod_mul_distrib]
  ring

theorem pool_eq (U : Finset (Fin H)) (v : Fin H → ℚ) (r : Fin H → Fees)
    (k lag : ℕ) (rs : List Marker) (count : U.card = H-k-rs.length)
    (shape : ∀ X ⊆ U, (List.ofFn (chosen U X r)).Perm (schedule H k X.card lag rs))
    (T : Rolling.Table) :
    mixedSum (available U v r) T =
      ∑ f ∈ range (H-k-rs.length+1), subsetCost U v f *
        visit lag rs (sideRow T H k rs.length f) := by
  unfold mixedSum
  simp_rw [available_eq,sum_mul]
  rw [sum_comm,sum_powerset,count]
  apply sum_congr rfl
  intro f _
  rw [subsetCost,sum_mul]
  refine sum_congr rfl fun X hx => ?_
  obtain ⟨xu,xc⟩ := mem_powersetCard.mp hx
  rw [←xc,←mixedSum_eq k X.card lag rs _ (shape X xu) T,mixedSum,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

#print axioms pool_eq
end OrderedPrefix
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
