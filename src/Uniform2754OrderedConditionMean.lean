import Uniform2754OrderedConditionalPrice
namespace Uniform2754.PriceBridge.OrderedReserve.Conditional
open Finset
open scoped Classical
noncomputable section
variable {X Y I : Type} [DecidableEq Y] [DecidableEq I] [Fintype I]

theorem bestFiber (U : Finset X) (one : U.Nonempty) (key : X → Y) (bill : X → ℚ) :
    ∃ y,(U.filter fun x => key x=y).Nonempty ∧
      (∑ x∈U,bill x) / U.card ≤ (∑ x∈U.filter (fun x => key x=y),bill x) /
        (U.filter fun x => key x=y).card := by
  let V := U.image key
  let D (y : Y) := U.filter fun x => key x=y
  let cost (y : Y) := (∑ x∈D y,bill x) / (D y).card
  have full (y) (hy : y∈V) : (D y).Nonempty := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  obtain ⟨i,hi,best⟩ := exists_max_image V cost (one.image key)
  refine ⟨i,full i hi,(div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr one))).mpr ?_⟩
  have maps : ∀ x∈U,key x∈V := fun x hx => mem_image_of_mem key hx
  have mass := sum_fiberwise_of_maps_to maps (fun _ => (1:ℚ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at mass
  change (∑ x∈U,bill x) ≤ cost i * U.card
  rw [←sum_fiberwise_of_maps_to maps bill,←mass,mul_sum]
  exact sum_le_sum fun y hy =>
    (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr (full y hy)))).mp (best y hy)

def strata (U : I → Finset X) (key : I → X → Y) (z : I → Y) :=
  fun i => (U i).filter fun x => key i x=z i

theorem conditionMean (U : I → Finset X) (one : (Fintype.piFinset U).Nonempty)
    (key : I → X → Y) (bill : (I → X) → ℚ) :
    ∃ z,(∀ i,(strata U key z i).Nonempty) ∧ mean U bill ≤ mean (strata U key z) bill := by
  let label (x : I → X) := fun i => key i (x i)
  obtain ⟨z,full,top⟩ := bestFiber _ one label bill
  have eq : ((Fintype.piFinset U).filter fun x => label x=z) =
      Fintype.piFinset (strata U key z) := by
    ext x
    simp only [mem_filter,Fintype.mem_piFinset,strata,label,funext_iff,forall_and]
  rw [eq] at full top
  obtain ⟨x,hx⟩ := full
  exact ⟨z,fun i => ⟨x i,Fintype.mem_piFinset.mp hx i⟩,top⟩
#print axioms conditionMean
end
end Uniform2754.PriceBridge.OrderedReserve.Conditional
