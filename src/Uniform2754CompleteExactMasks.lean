import Uniform2754CompleteCumulative
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

/-- Each subset occurs once in the fixed test order. -/
theorem mask_unique : ∀ m ∈ masks, ∀ v ∈ masks,
    m.toFinset = v.toFinset → m = v := by decide +kernel

theorem invertMasks (F G : Mask → ℚ)
    (sums : ∀ D, (∑ m ∈ above D, F m) = ∑ m ∈ above D, G m)
    (m : Mask) (hm : m ∈ masks) : F m = G m := by
  have self : m ∈ above m.toFinset := mem_filter.mpr ⟨hm,Subset.rfl⟩
  have eq : ∀ v ∈ (above m.toFinset).erase m, F v = G v := by
    intro v hv
    obtain ⟨ne,h⟩ := mem_erase.mp hv
    obtain ⟨mv,sub⟩ := mem_filter.mp h
    have lt : m.toFinset.card < v.toFinset.card :=
      card_lt_card ⟨sub,fun anti => ne (mask_unique v mv m hm (Subset.antisymm anti sub))⟩
    have hi : v.toFinset.card ≤ 4 := (card_le_univ _).trans_eq (Fintype.card_fin _)
    exact invertMasks F G sums v mv
  have t := sums m.toFinset
  rw [← add_sum_erase _ F self,← add_sum_erase _ G self,sum_congr rfl eq] at t
  exact add_right_cancel t
termination_by 4-m.toFinset.card
decreasing_by omega

#print axioms invertMasks

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
