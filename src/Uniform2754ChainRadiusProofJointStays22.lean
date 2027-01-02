import Uniform2754ChainRadiusProofJointUniversal22
import Uniform2754ChainRadiusProofJointAllMasks22
import Uniform2754ChainRadiusProofJointTilt22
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
section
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


open MenuDP
open Bands.Cohorts.ChainRim.Adjusted.Tight

variable {ratio : ℕ}

def Ratio22 (m : Mask) (ratio : ℕ) : Prop :=
  ∀ (big : Bool) (x h : ℕ), x ≤ 8 → h ≤ x →
    initialRows 22 0 14 m big x 0 h * 1000000 ≤ initialRows 22 0 14 {0} big x 0 h * ratio

theorem groupRatio22 (hh : Ratio22 m ratio) (lim : ℕ) (v : Mask) (D j a : ℕ) (hd : D ≤ 8) :
    integerGroup 22 0 8 lim m v D j a * 1000000 ≤ integerGroup 22 0 8 lim {0} v D j a * ratio := by
  simp only [integerGroup,sparseCell,loopEq,sum_mul]
  refine sum_le_sum fun B _ => sum_le_sum fun r _ => sum_le_sum fun x _ =>
    sum_le_sum fun h hx => ?_
  rw [mem_range] at hx
  split
  · unfold raiseTicket
    rw [mul_right_comm _ _ 1000000,mul_right_comm _ _ ratio,mul_right_comm _ _ 1000000,mul_right_comm _ _ ratio,mul_right_comm _ _ 1000000,mul_right_comm _ _ ratio]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (hh B.high x h (by omega) (by omega))))
  simp

theorem directRatio22 (hh : Ratio22 m ratio) (unit p D : ℕ) (hd : D ≤ 8) :
    directTable unit 22 0 m 8 8 0 p 0 true D 0 * 1000000 ≤
      directTable unit 22 0 {0} 8 8 0 p 0 true D 0 * ratio := by
  simp only [directTable,sum_mul]
  refine sum_le_sum fun v _ => sum_le_sum fun j _ => ?_
  rw [mul_assoc,mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  simp only [directRow,sum_mul]
  refine sum_le_sum fun a _ => sum_le_sum fun k _ => ?_
  unfold dotDigit
  rw [mul_right_comm _ _ 1000000,mul_right_comm _ _ ratio,mul_right_comm _ _ 1000000,mul_right_comm _ _ ratio,mul_right_comm _ _ 1000000,mul_right_comm _ _ ratio]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (groupRatio22 hh _ _ _ _ _ hd)))

theorem transferRatio22 (b A : ℕ) (freq : Code → ℕ) (n : mass freq (fun _ => 1) ≤ 28)
    (Y : ℕ → ℕ → Channel) (S R : ℕ) (s : 0 < S) (r : 0 < R)
    (w : ℕ → ℕ) (safe : (∑ i ∈ range (29*b+1), w i)*2^128 ≤ R)
    (pay : ∀ i ∈ range (29*b+1),
      coldWeights b A (hotGroups freq) (quietGroups freq) Y i * 1000000 * S ≤ (w i:ℚ)*ratio) :
    lookup b A freq Y * 1000000 ≤ (readPrice b w freq R : ℚ)*ratio / S := by
  rw [le_div_iff₀ (by positivity : (0:ℚ)<S),coldEq b A freq n Y,coldLinear,
    readPrice,←packedCold _ _ _ _ n safe r,sum_mul,sum_mul,Nat.cast_sum,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [Nat.cast_mul,mul_comm (w i:ℚ),mul_assoc,mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [mul_assoc] using pay i hi

theorem coldRatio22 {freq : Code → ℕ} {w : Window} {E L : ℕ} (ok : Possible 22 0 w E L freq)
    (eb : mass freq (fun _ => 1) = 8) (ea : mass freq (fun c => c.2.2.2) = 0)
    (hh : Ratio22 m ratio) (hl : m ∈ Bands.first 0) (M : Table 22 0 m 8 0 8 0)
    (R : ℕ → Fin 16 → ℕ → ℕ)
    (rank : ∀ p ≤ 6, ∀ i j, j ≤ 8+p →
      finalCost HistU16B8N1.catalogue 8 (2^500) (8+p) p 0 j i ≤ R p i j)
    (pay : ∀ p ≤ 6, ∀ D, 2 ≤ D → D ≤ 8-p → gridFee R p D * 2^320 ≤
      _root_.RadiusMini.R22Grid.weight (29*D+p) * common (2^500) 22) :
    histTotal 22 16 0 m freq 8 0 * 1000000 ≤ (readPrice 8 _root_.RadiusMini.R22Grid.weight freq _root_.RadiusMini.R22Grid.radix : ℚ)*ratio / ((2^320 : ℕ):ℚ) := by
  have small := eb.le.trans (show 8 ≤ 28 by decide)
  rw [shareTable ok (by decide) 16 m 8 0 8 0 eb ea (by decide) M]
  have safe : (∑ i ∈ range (29*8+1), _root_.RadiusMini.R22Grid.weight i)*2^128 ≤ _root_.RadiusMini.R22Grid.radix := by
    rw [listSums]
    exact _root_.RadiusMini.R22Grid.price.1
  have h : freq (2,1,2,1) = 0 ∧ freq (4,1,4,1) = 0 ∧ freq (8,0,8,1) = 0 := by
    simp [mass,ten] at ea
    omega
  have h1 : hotGroups freq = hotGroups freq22 := by
    simp only [hotGroups,hotCodes,List.map_cons,List.map_nil,groupOf,h.1,h.2.1,h.2.2]
    rfl
  have h2 : quietGroups freq = quietGroups freq22 := by
    simp only [quietGroups,h.1,h.2.1,h.2.2]
    rfl
  refine transferRatio22 8 0 freq small _ _ _ (by positivity) (by unfold _root_.RadiusMini.R22Grid.radix; positivity)
    _root_.RadiusMini.R22Grid.weight safe ?_
  intro i _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (numericUpper (unit:=2^500) (by positivity) (by decide) (by decide) hl 16 8 8 0
      (by decide) (by decide) _ small M i) (by norm_num)) (Nat.cast_nonneg _)).trans ?_
  rw [h1,h2,entry22]
  split
  · rename_i bounded
    have hpos : 0 < (common (2^500) 22 : ℚ) := by
      unfold common Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator MenuDP.precision
      positivity
    have hh : directTable (2^500) 22 0 m 8 8 0 (i%29) 0 true (i/29) 0 * 1000000 * 2^320 ≤
        _root_.RadiusMini.R22Grid.weight (29*(i/29)+i%29) * ratio * common (2^500) 22 := by
      refine (Nat.mul_le_mul_right _ (directRatio22 hh _ _ _ (by clear * - bounded;omega))).trans ?_
      rw [mul_right_comm _ ratio,mul_right_comm _ ratio]
      refine Nat.mul_le_mul_right _ ?_
      by_cases lo : i/29 ≤ 1
      · rw [free22 _ _ _ lo,zero_mul]
        exact Nat.zero_le _
      have hp : i%29 ≤ 6 := by clear * - bounded lo; omega
      have hD : 2 ≤ i/29 := Nat.lt_of_not_ge lo
      exact (Nat.mul_le_mul_right _ (gridLe R rank (i%29) hp (i/29))).trans
        (pay (i%29) hp (i/29) hD bounded.2)
    rw [show 29*(i/29)+i%29=i by clear * - i; omega] at hh
    rw [numericTable,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hpos]
    exact_mod_cast hh
  simp only [zero_mul]
  positivity


#print axioms coldRatio22
end Joint
end LatePair
end Duty
end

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


open MenuDP
open Bands.Cohorts.ChainRim.Adjusted.Tight

variable {ratio : ℕ}

theorem ratioAt22 (hh : Ratio22 m ratio) (unit s p D : ℕ) (hd : D ≤ 8) :
    directTable unit 22 0 m s 8 0 p 0 true D 0 * 1000000 ≤
      directTable unit 22 0 {0} s 8 0 p 0 true D 0 * ratio := by
  simp only [directTable,sum_mul]
  refine sum_le_sum fun v _ => sum_le_sum fun j _ => ?_
  rw [mul_assoc,mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  simp only [directRow,sum_mul]
  refine sum_le_sum fun a _ => sum_le_sum fun k _ => ?_
  unfold dotDigit
  rw [mul_right_comm _ _ 1000000,mul_right_comm _ _ ratio,mul_right_comm _ _ 1000000,mul_right_comm _ _ ratio,mul_right_comm _ _ 1000000,mul_right_comm _ _ ratio]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (groupRatio22 hh _ _ _ _ _ hd)))


def Forecast22 (W : ℕ → ℕ → ℕ) (s : ℕ) :=
  (∑ i ∈ range (29*8+1), W s i)*2^128 ≤ 2^512 ∧
    ∀ p ≤ 6, ∀ D, 2 ≤ D → D ≤ 8-p →
      directTable (2^500) 22 0 {0} s 8 0 p 0 true D 0 * 2^320 ≤
        W s (29*D+p) * common (2^500) 22

def rawAt22 (W : ℕ → ℕ → ℕ) (freq : Code → ℕ) (s : ℕ) :=
  (readPrice 8 (W s) freq (2^512) : ℚ) / ((2^320 : ℕ):ℚ)

theorem arbitraryStay22 {freq : Code → ℕ} {w : Window} {E L : ℕ} (ok : Possible 22 0 w E L freq)
    (eb : mass freq (fun _ => 1) = 8) (ea : mass freq (fun c => c.2.2.2) = 0)
    (s : ℕ) (hs : s ≤ 14) (W : ℕ → ℕ → ℕ) (fc : Forecast22 W s)
    (hl : m ∈ Bands.first 0) :
    histTotal 22 16 0 m freq s 0 * 1000000 ≤
      (readPrice 8 (W s) freq (2^512) : ℚ)*multiplier m / ((2^320 : ℕ):ℚ) := by
  let M := tableDefault 22 0 m s 0 8 0
  have hh : Ratio22 m (multiplier m) :=
    fun big x h hx hp => costLe22 m big (slotPosition m) (placeSlot m) x h hx hp
  have lim : s+8 ≤ 22 := by omega
  have small := eb.le.trans (show 8 ≤ 28 by decide)
  rw [shareTable ok (by decide) 16 m s 0 8 0 eb ea lim M]
  have h : freq (2,1,2,1) = 0 ∧ freq (4,1,4,1) = 0 ∧ freq (8,0,8,1) = 0 := by
    simp [mass,ten] at ea
    omega
  have h1 : hotGroups freq = hotGroups freq22 := by
    simp only [hotGroups,hotCodes,List.map_cons,List.map_nil,groupOf,h.1,h.2.1,h.2.2]
    rfl
  have h2 : quietGroups freq = quietGroups freq22 := by
    simp only [quietGroups,h.1,h.2.1,h.2.2]
    rfl
  refine transferRatio22 8 0 freq small _ _ _ (by positivity) (by positivity)
    (W s) fc.1 ?_
  intro i _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (numericUpper (unit:=2^500) (by positivity) (by decide) (by decide) hl 16 s 8 0
      lim (by decide) _ small M i) (by norm_num)) (Nat.cast_nonneg _)).trans ?_
  rw [h1,h2,entry22]
  split
  · rename_i bounded
    have hpos : 0 < (common (2^500) 22 : ℚ) := by
      unfold common Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator MenuDP.precision
      positivity
    have hh : directTable (2^500) 22 0 m s 8 0 (i%29) 0 true (i/29) 0 * 1000000 * 2^320 ≤
        W s (29*(i/29)+i%29) * multiplier m * common (2^500) 22 := by
      refine (Nat.mul_le_mul_right _ (ratioAt22 hh _ _ _ _ (by clear * - bounded;omega))).trans ?_
      rw [mul_right_comm _ (multiplier m),mul_right_comm _ (multiplier m)]
      refine Nat.mul_le_mul_right _ ?_
      by_cases lo : i/29 ≤ 1
      · simp [directTable,directRow,dotDigit,emptyGroup22 _ _ lo]
      have hp : i%29 ≤ 6 := by clear * - bounded lo; omega
      have hD : 2 ≤ i/29 := Nat.lt_of_not_ge lo
      exact fc.2 (i%29) hp (i/29) hD bounded.2
    rw [show 29*(i/29)+i%29=i by clear * - i; omega] at hh
    rw [numericTable,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hpos]
    exact_mod_cast hh
  simp only [zero_mul]
  positivity


#print axioms arbitraryStay22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
