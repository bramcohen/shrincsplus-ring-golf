import Uniform2754ChainRadiusProofRank
import Uniform2754ChainRadiusProofJointValue
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

namespace Joint

theorem synthetic {s p y n : ℕ} (lim : s+p ≤ n) (lo : y ≤ p) :
    ∃ (g : Fin n → Status) (S : Finset (Fin n)), S ⊆ Cohorts.eligible 8 g ∧
      (Cohorts.live g).card = s ∧ S.card = p ∧ (S ∩ layer 8 2 g).card = y := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq
    (s:= (univ : Finset (Fin n))) (n:=s) (by simp;omega)
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq
    (s:=univ \ A) (n:=p) (by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,ha];omega)
  obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq (s:=S) (n:=y) (by omega)
  let g := fun j : Fin n =>
    if j ∈ A then Status.centered else
    if j ∈ Y then Status.released 6 0 1 false else Status.released 5 0 1 false
  have free (j : Fin n) (hj : j ∈ S) : j ∉ A := (mem_sdiff.mp (hS hj)).2
  have h : Cohorts.live g = A := by
    ext j
    rw [Cohorts.live,mem_filter]
    by_cases a : j ∈ A <;> by_cases b : j ∈ Y <;> simp [g,a,b,Status.live]
  refine ⟨g,S,?_,by rw [h,ha],hs,?_⟩
  · intro j hj
    by_cases b : j ∈ Y
    · exact mem_union_left _ (show j ∈ layer 8 2 g by
        rw [layer,if_pos (by decide)]
        exact mem_filter.mpr ⟨mem_univ _,0,1,false,by simp [g,free j hj,b]⟩)
    exact mem_union_right _ (mem_union_left _ (show j ∈ layer 8 3 g by
      rw [layer,if_pos (by decide)]
      exact mem_filter.mpr ⟨mem_univ _,0,1,false,by simp [g,free j hj,b]⟩))
  have eq : S ∩ layer 8 2 g = Y := by
    ext j
    by_cases a : j ∈ S
    · by_cases b : j ∈ Y <;> simp [a,layer,released,g,free j a,b]
    simp [a,mt (@hY j) a]
  rw [eq,hy]

theorem anyRank {s p y n : ℕ} (lim : s+p ≤ n) (lo : y ≤ p)
    (u : ℕ) (v : Mask) (F : ℕ → ℚ) (nn : ∀ j,0 ≤ F j) :
    max 0 (evalPowers u 8 v 1 s p y F) =
      ∑ j ∈ range (n+1), rankPrice u v s p y j * F j := by
  obtain ⟨g,S,h,rfl,rfl,rfl⟩ := synthetic lim lo
  refine (congrArg (max (0:ℚ)) (expandRanks u v S h F)).trans ?_
  exact max_eq_right (sum_nonneg fun j _ => mul_nonneg (rankNN u v S h j) (nn j))

theorem diagonal {freq : Code → ℕ} {cs : List Code} {x : Summary8}
    (h : Reached freq cs x) :
    x.2 = x.1 ∧ x.2 .shared = x.1 .count := by
  induction h with
  | zero => exact ⟨rfl,rfl⟩
  | @add cs c x i hi tail ih =>
    constructor
    · simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,ih.1]
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,ih.2,feature]

#print axioms anyRank
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
