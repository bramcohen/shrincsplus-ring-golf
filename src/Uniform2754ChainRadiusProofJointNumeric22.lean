import Uniform2754ChainRadiusProofJointSparse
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
open _root_.Uniform2754.Small.Packed
set_option exponentiation.threshold 8192

theorem loneHot (k : ℕ) : lanePrice (hotGroups freq22) 1 0 k = if k=0 then 1 else 0 := by
  have h : jointPack (29-1) (2^128) ((hotGroups freq22).map (setLane 1)) = 1 := by
    decide +kernel
  rw [lanePrice,h,limb,add_zero]
  split
  · subst k; norm_num
  rename_i hk
  have e : 1 < ((2:ℕ)^128)^(29*k) := one_lt_pow₀ (by decide) (by omega)
  rw [Nat.div_eq_of_lt e]
  simp

theorem loneQuiet (k : ℕ) : lanePrice (quietGroups freq22) 1 0 k = if k=0 then 1 else 0 := by
  have h : jointPack (29-1) (2^128) ((quietGroups freq22).map (setLane 1)) = 1 := by
    decide +kernel
  rw [lanePrice,h,limb,add_zero]
  split
  · subst k; norm_num
  rename_i hk
  have e : 1 < ((2:ℕ)^128)^(29*k) := one_lt_pow₀ (by decide) (by omega)
  rw [Nat.div_eq_of_lt e]
  simp

theorem onlyCold (Y : ℕ → ℕ → Channel) (i : ℕ) :
    coldWeights 8 0 (hotGroups freq22) (quietGroups freq22) Y i =
    ∑ p ∈ range 9, ∑ D ∈ range (8-p+1), if 29*D+p=i then Y p 0 true D 0 else 0 := by
  unfold coldWeights coldPiece
  refine sum_congr rfl fun p hp => ?_
  have h : p ≤ 8 := by rw [mem_range] at hp;omega
  have age : admissibleAges 8 0 p = {0} := by
    ext t
    simp [admissibleAges];omega
  rw [age,sum_singleton]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_eq_single_of_mem 0 (by simp)]
  · simp [loneHot,loneQuiet,ite_mul]
  intro k _ hk
  simp [loneHot,loneQuiet,hk]

theorem entry22 (Y : ℕ → ℕ → Channel) (i : ℕ) :
    coldWeights 8 0 (hotGroups freq22) (quietGroups freq22) Y i =
    if i%29 ≤ 8 ∧ i/29 ≤ 8-i%29 then Y (i%29) 0 true (i/29) 0 else 0 := by
  rw [onlyCold]
  split
  · rename_i ok
    rw [sum_eq_single_of_mem (i%29) (by simp;omega)]
    · rw [sum_eq_single_of_mem (i/29) (mem_range.mpr (by omega)),if_pos (by omega)]
      intro D _ ne; rw [if_neg (by omega)]
    intro p hp ne
    rw [mem_range] at hp
    exact sum_eq_zero fun D _ => if_neg (by omega)
  rename_i no
  refine sum_eq_zero fun p hp => sum_eq_zero fun D hD => ?_
  rw [mem_range] at hp hD
  exact if_neg (by omega)

theorem numeric22 {w : Window} {E L : ℕ} (ok : Possible 22 0 w E L freq22)
    {l : Mask} (hl : l ∈ Bands.first 0) (M : Table 22 0 l 8 0 8 0)
    (pay : ∀ p ≤ 8, ∀ D ≤ 8-p, directTable (2^500) 22 0 l 8 8 0 p 0 true D 0 * 2^320 ≤
      _root_.RadiusMini.R22.weight (29*D+p) * common (2^500) 22) :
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
  intro i _
  refine (mul_le_mul_of_nonneg_right
    (numericUpper (unit:=2^500) (by positivity) (by decide) (by decide) hl 16 8 8 0
      (by decide) (by decide) _ small M i) (Nat.cast_nonneg _)).trans ?_
  rw [entry22]
  split
  · rename_i h
    have hpos : 0 < (common (2^500) 22 : ℚ) := by
      unfold common Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator MenuDP.precision
      positivity
    have hh := pay _ h.1 _ h.2
    rw [show 29*(i/29)+i%29=i by omega] at hh
    rw [numericTable,div_mul_eq_mul_div,div_le_iff₀ hpos]
    exact_mod_cast hh
  rw [zero_mul]
  exact Nat.cast_nonneg _

#print axioms numeric22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
