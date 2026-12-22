import Uniform2754OrderedPrefixEmbeddings

namespace Uniform2754.OrderedAssign.Prefix
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {I : Type} [DecidableEq I] [Fintype I]

/-- Sum over marked sets once the helper bill depends only on the image. -/
theorem weightedSets (m : ℕ) (W : I → ℚ) (B : Finset I → ℚ) :
    (∑ f : Fin m ↪ I, (∏ j, W (f j)) * B (used f)) =
      (m.factorial:ℚ) * ∑ T ∈ univ.powersetCard m, (∏ a ∈ T, W a) * B T := by
  have all : picks (Fin m) (univ : Finset I) = univ := by
    ext f
    simp [picks]
  have maps : ∀ f : Fin m ↪ I, f ∈ univ → used f ∈ univ.powersetCard m :=
    fun f _ => mem_powersetCard.mpr ⟨subset_univ _,by rw [used_card,Fintype.card_fin]⟩
  rw [← sum_fiberwise_of_maps_to maps,mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have c := fiber (J:=Fin m) univ T (by simpa using hT)
  rw [all,Fintype.card_fin] at c
  rw [← c,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun f hf => ?_
  rw [← (mem_filter.mp hf).2,used,prod_image f.injective.injOn]

#print axioms weightedSets
end
end Uniform2754.OrderedAssign.Prefix
