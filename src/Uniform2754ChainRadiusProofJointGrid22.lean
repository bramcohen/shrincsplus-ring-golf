import Uniform2754ChainRadiusProofJointEnvelope22Grid
import Uniform2754ChainRadiusProofJointJoined22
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
open Bands.Cohorts.ChainRim
open _root_.RadiusMini.R22Grid
set_option exponentiation.threshold 32768

theorem gridActual22 :
    readPrice 8 _root_.RadiusMini.R22Grid.weight freq22 _root_.RadiusMini.R22Grid.radix = answer := by
  have e : reverseTable 232 _root_.RadiusMini.R22Grid.weight _root_.RadiusMini.R22Grid.radix = rev :=
    listSums _ _
  unfold readPrice
  rw [show 29*8 = (232:ℕ) by decide,e]
  exact _root_.RadiusMini.R22Grid.price.2

theorem gridScope22 (Y : ℕ → ℕ → Channel)
    (pay : ∀ i ∈ range 233,coldWeights 8 0 (hotGroups freq22)
      (quietGroups freq22) Y i * ((2^320 : ℕ):ℚ) ≤ (_root_.RadiusMini.R22Grid.weight i : ℚ)) :
    lookup 8 0 freq22 Y ≤ (answer:ℚ) / ((2^320 : ℕ):ℚ) := by
  have small : mass freq22 (fun _ => 1) ≤ 28 := by
    rw [(sizes freq22).1,(sizes freq22).2.1,(sizes freq22).2.2.1,(sizes freq22).2.2.2]
    decide +kernel
  have safe : (∑ i ∈ range (29*8+1), _root_.RadiusMini.R22Grid.weight i)*2^128 ≤ _root_.RadiusMini.R22Grid.radix := by
    rw [listSums]
    exact _root_.RadiusMini.R22Grid.price.1
  rw [←gridActual22]
  exact transfer 8 0 freq22 small Y _ _ (by positivity) (by unfold _root_.RadiusMini.R22Grid.radix;positivity)
    _root_.RadiusMini.R22Grid.weight safe pay

#print axioms gridActual22

def gridFee (R : ℕ → Fin 16 → ℕ → ℕ) (p D : ℕ) :=
  ∑ v : Mask, ∑ j ∈ range (8+p+1),
    R p (maskSlot v) j * directRow (neutral 22 0 8 0 8 0 p 0 j) 22 0 8 {0} v D 0

theorem gridLe (R : ℕ → Fin 16 → ℕ → ℕ)
    (rank : ∀ p ≤ 6, ∀ i j, j ≤ 8+p →
      finalCost HistU16B8N1.catalogue 8 (2^500) (8+p) p 0 j i ≤ R p i j)
    (p : ℕ) (hp : p ≤ 6) (D : ℕ) :
    directTable (2^500) 22 0 {0} 8 8 0 p 0 true D 0 ≤ gridFee R p D := by
  refine sum_le_sum fun v _ => ?_
  rw [←sum_subset (range_mono (show 8+p+1 ≤ 22+1 by omega)) (by
    intro j _ hj
    rw [mem_range] at hj
    simp [directRank,show ¬ j ≤ 8+p by omega])]
  refine sum_le_sum fun j hj => Nat.mul_le_mul_right _ ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  simpa [directRank,h] using rank p hp (maskSlot v) j h

theorem grid22 {w : Window} {E L : ℕ} (ok : Possible 22 0 w E L freq22)
    (hl : ({0} : Mask) ∈ Bands.first 0) (M : Table 22 0 {0} 8 0 8 0)
    (R : ℕ → Fin 16 → ℕ → ℕ)
    (rank : ∀ p ≤ 6, ∀ i j, j ≤ 8+p →
      finalCost HistU16B8N1.catalogue 8 (2^500) (8+p) p 0 j i ≤ R p i j)
    (pay : ∀ p ≤ 6, ∀ D, 2 ≤ D → D ≤ 8-p → gridFee R p D * 2^320 ≤
      _root_.RadiusMini.R22Grid.weight (29*D+p) * common (2^500) 22) :
    histTotal 22 16 0 {0} freq22 8 0 ≤ (_root_.RadiusMini.R22Grid.answer:ℚ) / ((2^320 : ℕ):ℚ) := by
  have eb : mass freq22 (fun _ => 1) = 8 := by
    rw [(sizes freq22).1,(sizes freq22).2.1,(sizes freq22).2.2.1,(sizes freq22).2.2.2]
    decide +kernel
  have ea : mass freq22 (fun c => c.2.2.2) = 0 := by
    have ht : tierSize freq22 1 = 0 := by rw [(sizes freq22).2.1]; decide +kernel
    rw [←ht,tierSize]
    simp [mass,ten,tier]
  have small := eb.le.trans (show 8 ≤ 28 by decide)
  rw [shareTable ok (by decide) 16 {0} 8 0 8 0 eb ea (by decide) M]
  apply gridScope22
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
    have hh : directTable (2^500) 22 0 {0} 8 8 0 (i%29) 0 true (i/29) 0 * 2^320 ≤
        _root_.RadiusMini.R22Grid.weight (29*(i/29)+i%29) * common (2^500) 22 := by
      by_cases lo : i/29 ≤ 1
      · rw [free22 _ _ _ lo,zero_mul]
        exact Nat.zero_le _
      exact (Nat.mul_le_mul_right _ (gridLe R rank _ (by omega) _)).trans
        (pay _ (by omega) _ (by omega) h.2)
    rw [show 29*(i/29)+i%29=i by omega] at hh
    rw [numericTable,div_mul_eq_mul_div,div_le_iff₀ hpos]
    exact_mod_cast hh
  rw [zero_mul]
  exact Nat.cast_nonneg _


#print axioms grid22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
