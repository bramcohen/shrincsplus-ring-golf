import Uniform2754ChainRadiusProofJointReceipt22
import Uniform2754ChainRadiusProofJointOrder
import Uniform2754ChainRimStack
import Uniform2754ChainRadiusProofJointLibrary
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
open Polynomial _root_.Uniform2754.Small.Packed

theorem laneGrowth (freq : Code → ℕ) (n : mass freq (fun _ => 1) ≤ 28)
    (m D : ℕ) : lanePrice (quietGroups freq) 1 m D ≤ lanePrice (hotGroups freq) 1 m D := by
  let poly := fun L : List Group => jointSeries 28 (L.map (setLane 1))
  have read (L : List Group) (sz : jointPack 28 1 (L.map (setLane 1)) < 2^128) :
      lanePrice L 1 m D = (((poly L).coeff (29*D+m) : ℕ):ℚ) := by
    have fit : (poly L).eval 1 < 2^128 := by unfold poly; rw [jointEval]; exact sz
    have eq := polynomial_limb _ _ fit (29*D+m)
    unfold poly at eq
    rw [jointEval] at eq
    exact congrArg (fun x : ℕ => (x:ℚ)) eq
  have sz : jointPack 28 1 ((quietGroups freq).map (setLane 1)) < 2^128 := by
    apply safeLane _ _ (show span (quietGroups freq) ≤ 28 from (spanBound freq n).2)
    simp [quietGroups]
  rw [read _ sz,read _ (hotSize freq n)]
  refine Nat.cast_le.mpr (growsCoeff ?_ _)
  simp only [poly,quietGroups,hotGroups,hotCodes,List.map_cons,List.map_nil,jointSeries,setLane,groupOf]
  refine growsMul (growsRefl _) (growsMul (growsRefl _) (growsMul (growsPow ?_ _) (growsRefl _)))
  exact ⟨Polynomial.C 8 * Polynomial.X^1,by simp [add_comm]⟩

theorem coldMonotone {b A : ℕ} (freq : Code → ℕ) (n : mass freq (fun _ => 1) ≤ 28)
    {Y Z : ℕ → ℕ → Channel}
    (h : ∀ p ≤ b, ∀ t ≤ p, ∀ a D, D ≤ b-p → ∀ k ≤ D, Y p t a D k ≤ Z p t a D k)
    (i : ℕ) :
    coldWeights b A (hotGroups freq) (quietGroups freq) Y i ≤
      coldWeights b A (hotGroups freq) (quietGroups freq) Z i := by
  unfold coldWeights coldPiece
  refine sum_le_sum fun p hp => sum_le_sum fun t ht => sum_le_sum fun D hD => sum_le_sum fun k hk => ?_
  have ht' := mem_range.mp (mem_filter.mp ht).1
  simp only [mem_range] at hp hD hk
  have g := h p (by omega) t (by omega)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (g false D (by omega) k (by omega)) (sub_nonneg.mpr (laneGrowth freq n t k)))
    (mul_le_mul_of_nonneg_left (g true D (by omega) k (by omega)) (Nat.cast_nonneg _)))
    (by dsimp only; split <;> norm_num)

#print axioms coldMonotone
end Joint
namespace Joint
open MenuDP

def readyTable (n u : ℕ) (d : Fin 4) (l : Mask) (s b A : ℕ) :=
  libraryTable actualRaw.expand n d l s b A (fun v p y j => rankPrice u v s p y j)

theorem readyUpper (lo : 3 ≤ n) (hi : n ≤ 28) {l : Mask} (hl : l ∈ Bands.first d)
    (u s b A : ℕ) (h : s+b ≤ n) (freq : Code → ℕ) (small : mass freq (fun _ => 1) ≤ 28)
    (M : Table n d l s 0 b A) (i : ℕ) :
    coldWeights b A (hotGroups freq) (quietGroups freq) (sharedTable n u d l s 0 b A M) i ≤
      coldWeights b A (hotGroups freq) (quietGroups freq) (readyTable n u d l s b A) i := by
  refine coldMonotone freq small ?_ i
  intro p hp t ht a D hD k _
  exact libraryEnvelope actualRaw.expand menuVerified lo hi hl u s b A _ M p t (by omega) ht
    (fun _ _ _ _ _ => le_rfl) a (by omega) k

theorem receipt22 {w : Window} {E L : ℕ} (ok : Possible 22 0 w E L freq22) {l : Mask} (hl : l ∈ Bands.first 0)
    (M : Table 22 0 l 8 0 8 0)
    (pay : ∀ i ∈ range 233, coldWeights 8 0 (hotGroups freq22) (quietGroups freq22)
      (readyTable 22 16 0 l 8 8 0) i * ((2^320 : ℕ):ℚ) ≤ (_root_.RadiusMini.R22.weight i : ℚ)) :
    histTotal 22 16 0 l freq22 8 0 ≤ (_root_.RadiusMini.R22.answer:ℚ) / ((2^320 : ℕ):ℚ) := by
  have eb : mass freq22 (fun _ => 1) = 8 := by
    rw [(sizes freq22).1,(sizes freq22).2.1,(sizes freq22).2.2.1,(sizes freq22).2.2.2]
    decide +kernel
  have ea : mass freq22 (fun c => c.2.2.2) = 0 := by
    have ht : tierSize freq22 1 = 0 := by rw [(sizes freq22).2.1]; decide +kernel
    rw [←ht,tierSize]
    simp [mass,ten,tier]
  have small := eb.le.trans (show 8 ≤ 28 by decide)
  rw [shareTable ok (by decide) 16 l 8 0 8 0 eb ea (by decide) M]
  apply scope22
  intro i hi
  exact (mul_le_mul_of_nonneg_right
    (readyUpper (by decide) (by decide) hl 16 8 8 0 (by decide) _ small M i)
    (Nat.cast_nonneg _)).trans (pay i hi)

#print axioms receipt22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
