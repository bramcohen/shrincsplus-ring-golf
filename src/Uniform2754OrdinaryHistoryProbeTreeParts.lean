import Uniform2754OrdinaryHistoryProbeTreeReplace
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)
    (lo : 36 ≤ t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (R : Finset Probe)

variable [DecidableEq J] (j0 : J)

theorem parts {B : Type} [DecidableEq B] (U V : Finset B) (h : Disjoint U V)
    (f : Finset B → ℚ) :
    (∑ X ∈ (U ∪ V).powerset,(-1:ℚ)^X.card*f X) =
      ∑ Y ∈ U.powerset,(-1:ℚ)^Y.card *
        ∑ Z ∈ V.powerset,(-1:ℚ)^Z.card*f (Y ∪ Z) := by
  let g : Finset B × Finset B → Finset B := fun p => p.1 ∪ p.2
  let P := U.powerset ×ˢ V.powerset
  have k (p : Finset B × Finset B) (hp : p ∈ P) :
      (g p ∩ U,g p ∩ V)=p := by
    obtain ⟨i,j⟩ := mem_product.mp hp
    have a := mem_powerset.mp i
    have b := mem_powerset.mp j
    rw [disjoint_left] at h
    simp only [subset_iff] at a b
    apply Prod.ext <;> ext x <;> simp only [g,mem_inter,mem_union] <;> grind
  have inj : Set.InjOn g P := by
    intro p hp q hq z
    rw [←k p hp,←k q hq,z]
  have full : P.image g = (U ∪ V).powerset := by
    ext X
    rw [mem_image,mem_powerset]
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact union_subset_union (mem_powerset.mp (mem_product.mp hp).1)
        (mem_powerset.mp (mem_product.mp hp).2)
    intro e
    refine ⟨(X ∩ U,X ∩ V),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩,?_⟩
    ext x
    simp only [g,mem_inter,mem_union]
    simp only [subset_iff,mem_union] at e
    grind
  rw [←full,sum_image inj]
  unfold P
  rw [sum_product]
  apply sum_congr rfl
  intro Y hY
  rw [mul_sum]
  apply sum_congr rfl
  intro Z hZ
  have j := h.mono (mem_powerset.mp hY) (mem_powerset.mp hZ)
  simp only [g,card_union_of_disjoint j,pow_add,mul_assoc]

theorem familySum (t : ℕ) (n : ℕ) (f : Finset Probe → ℚ) :
    (∑ U ∈ (family t (words n)).powerset,(-1:ℚ)^U.card*f U) =
    ∑ X ∈ (words n).powerset,(-1:ℚ)^X.card*f (family t X) := by
  have e : Function.Injective (Probe.later t) := fun _ _ h => (Probe.later.inj h).2
  rw [family,powerset_image,sum_image (image_injOn_powerset_of_injOn e.injOn)]
  simp only [family,card_image_of_injective _ e]
#print axioms familySum
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
