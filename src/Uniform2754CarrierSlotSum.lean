import Uniform2754CarrierSlotWitness

/-! Sum over distinct slot keys once per mask. No separate multiplicity
estimate is needed for repeated stamp grades. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open _root_.Uniform2754.CarrierSlot
open scoped Classical
noncomputable section
namespace Coins.Account.CarrierFinite
open Colors Wide.Repair.Hybrid PhysicalRanks Rolling CarrierSupply CarrierAccept
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}
set_option maxHeartbeats 1800000

theorem slot_sum (m : Mask) :
    (∑ a ∈ (fiber (strips g q f d M z p σ) m).image slotKey, slotFee a) ≤
      _root_.Uniform2754.CarrierSlot.bucket (slotPlan M g q f d p) m
        (σ.1+σ.2.1) (slotIndex σ) := by
  refine bucket_le_of_keys (F:=slotPlan M g q f d p) (schedule_nn _ _ _ _ _) _ _ _ _
    slots slotFee (slots_inj m) ?_
  intro a ha
  obtain ⟨t,hfiber,rfl⟩ := mem_image.mp ha
  obtain ⟨ht,rfl⟩ := mem_filter.mp hfiber
  obtain ⟨b,⟨ok,rfl,rfl⟩,rfl⟩ := mem_strips.mp ht
  exact slot_witness ok

#print axioms slot_sum
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
