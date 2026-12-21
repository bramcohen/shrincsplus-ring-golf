import Uniform2754OrderedPrefixEmbeddings
namespace Uniform2754.OrderedAssign.Prefix
open Finset
open scoped Classical
noncomputable section

variable {n d : ℕ}

theorem sumUsed (P : Finset (Fin n) → ℚ) :
    (∑ f : Fin d ↪ Fin n,P (used f)) =
      (d.factorial:ℚ) * ∑ T∈(univ : Finset (Fin n)).powersetCard d,P T := by
  have allPicks : picks (Fin d) (univ : Finset (Fin n)) = univ := by
    unfold picks
    exact filter_eq_self.mpr fun _ _ => subset_univ _
  have maps : ∀ f : Fin d ↪ Fin n,f ∈ univ →
      used f ∈ (univ : Finset (Fin n)).powersetCard d :=
    fun f _ => mem_powersetCard.mpr ⟨subset_univ _,by rw [used_card,Fintype.card_fin]⟩
  rw [←sum_fiberwise_of_maps_to maps,mul_sum]
  apply sum_congr rfl
  intro T hT
  have hh : T ∈ univ.powersetCard (Fintype.card (Fin d)) := by
    rwa [Fintype.card_fin]
  have c := fiber (J:=Fin d) univ T hh
  rw [allPicks,Fintype.card_fin] at c
  rw [←c,←nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro f hf
  rw [(mem_filter.mp hf).2]

#print axioms sumUsed
end
end Uniform2754.OrderedAssign.Prefix
