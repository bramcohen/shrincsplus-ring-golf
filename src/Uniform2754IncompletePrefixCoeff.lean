import Uniform2754IncompletePrefixMarks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Forest

def coeff (w : Spot → ℚ) (s : Finset Spot) (r : ℕ) :=
  ∑ u ∈ s.powerset.filter (fun u => u.card = r), ∏ z ∈ u, w z

theorem coeffInsert (w : Spot → ℚ) {s : Finset Spot} {z : Spot} (new : z ∉ s) (r : ℕ) :
    coeff w (insert z s) (r+1) = coeff w s (r+1) + w z * coeff w s r := by
  simp only [coeff,sum_filter]
  rw [sum_powerset_insert new,mul_sum]
  congr 1
  apply sum_congr rfl
  intro u hu
  have fresh : z ∉ u := fun h => new (mem_powerset.mp hu h)
  rw [card_insert_of_notMem fresh,prod_insert fresh]
  simp [mul_ite]

theorem coeffMarks (R : Roots) (s : Finset Spot) (r : ℕ) :
    spotMarks R s r = coeff (fun z => labelPrice R r z.1) s r := by
  let a : ↥s ↪ Spot := ⟨Subtype.val,Subtype.val_injective⟩
  have full : univ.map a = s := by
    ext z
    simp [a]
  have eq : s.powerset = univ.powerset.image (fun u : Finset ↥s => u.map a) := by
    symm
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      exact mem_powerset.mpr ((map_subset_map.mpr (mem_powerset.mp hv)).trans full.le)
    rw [card_image_of_injective _ (Finset.map_injective a),card_powerset,card_powerset,
      card_univ,Fintype.card_coe]
  unfold coeff spotMarks
  rw [eq,filter_image,sum_image (Finset.map_injective a).injOn]
  simp only [card_map,prod_map]
  rfl

#print axioms coeffInsert
#print axioms coeffMarks
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
