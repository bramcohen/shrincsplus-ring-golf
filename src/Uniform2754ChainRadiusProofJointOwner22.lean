import Uniform2754ChainRadiusProofJointMixedWeighted22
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
set_option maxRecDepth 32000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1500000

def laneWord (cs : List Group) (age m D : ℕ) :=
  limb (2^128) (jointPack (29-age) (2^128) (cs.map (setLane 1))) (29*D+m)

abbrev OwnerFee := ℕ → ℕ → Bool → ℕ → ℕ → ℕ

def ownerPrice (b A : ℕ) (freq : Code → ℕ) (F : OwnerFee) :=
  ∑ p ∈ range (min 25 b+1), ∑ t ∈ admissibleAges b A p,
    ∑ D ∈ range (b-p+1), ∑ k ∈ range (D+1),
      let a := laneWord (coldGroups freq) 0 (p-t) (D-k)
      let h := laneWord (hotGroups freq) 1 t k
      let c := laneWord (quietGroups freq) 1 t k
      a*((h-c)*F p t false D k + c*F p t true D k)

theorem ownerPriceBound (b A : ℕ) (freq : Code → ℕ) (F : OwnerFee) (R : ℕ)
    (Y : ℕ → ℕ → Channel) (eq : ∀ p t bit D k, Y p t bit D k = (F p t bit D k : ℚ)/R) :
    max 0 (lookup b A freq Y) ≤ (ownerPrice b A freq F:ℚ)/R := by
  apply max_le (by positivity)
  simp only [lookup,dotCost,ownerPrice,Nat.cast_sum,sum_div]
  refine sum_le_sum fun p _ => sum_le_sum fun t _ =>
    sum_le_sum fun D _ => sum_le_sum fun k _ => ?_
  let a := laneWord (coldGroups freq) 0 (p-t) (D-k)
  let h := laneWord (hotGroups freq) 1 t k
  let c := laneWord (quietGroups freq) 1 t k
  have sub : (h:ℚ)-c ≤ ((h-c:ℕ):ℚ) := by
    by_cases hc : c ≤ h
    · rw [Nat.cast_sub hc]
    exact (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge hc))).trans (Nat.cast_nonneg _)
  simp only [eq,lots,Bool.false_eq_true,if_false,if_true]
  change (a:ℚ)*((h:ℚ)-c)*_ + (a:ℚ)*c*_ ≤ _
  refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sub (Nat.cast_nonneg a)) (by positivity)) le_rfl).trans ?_
  simp only [Nat.cast_mul,Nat.cast_add]
  unfold a c h
  apply le_of_eq
  ring

def rawWord22 (W : MixedGrid) (s A : ℕ) : OwnerFee :=
  fun p t bit D k => if D ≤ 1 then 0 else W s p D (if bit then t else t-1) (A-t-k)
def ownerQuote22 (W : MixedGrid) (freq : Code → ℕ) (s : ℕ) :=
  let A := mass freq (fun c => c.2.2.2)
  ownerPrice 8 A freq (rawWord22 W s A)
theorem mixedOwner22 (W : MixedGrid) (freq : Code → ℕ) (s : ℕ) :
    mixedRaw22 W freq s ≤ (ownerQuote22 W freq s:ℚ)/((2^320:ℕ):ℚ) := by
  refine ownerPriceBound _ _ _ _ _ _ ?_
  intro p t bit D k
  simp only [bareFee22,rawWord22]
  split <;> simp
#print axioms mixedOwner22
end Joint
namespace Joint
open _root_.RadiusMini.Bias Paired.Duty
set_option maxRecDepth 32000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1500000

def payOwner22 (k e : ℕ) (v : Bool) (W : MixedGrid) (freq : Code → ℕ) :=
  ∑ s ∈ range 15, bucket22 k e v s * ownerQuote22 W freq s
def payUnit22 : ℕ := 2^320*1000000*23120^15

theorem mixedCharge22 (k e : ℕ) (v : Bool) (W : MixedGrid) (freq : Code → ℕ) :
    mixedDot22 k e v W freq ≤ (payOwner22 k e v W freq:ℚ)/payUnit22 := by
  simp only [mixedDot22,payOwner22,Nat.cast_sum,sum_div]
  refine sum_le_sum fun s _ => ?_
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mixedOwner22 W freq s) (by norm_num)) (Nat.cast_nonneg _))
        (by positivity)).trans ?_
  unfold payUnit22
  push_cast
  apply le_of_eq
  ring

def closedOwner22 (k e : ℕ) (freq : Code → ℕ) :=
  payOwner22 k e true mixedFees freq + payOwner22 k e false mixedFees freq

theorem mixedBound22 [Fact _root_.Uniform2754.WarmReplay] {w : Window} {g : Fin 22 → Status} {p : Paired.Pick (Fin 22)}
    (h : Tagged 7 g w) (hp : Paired.weight g 16 7 p ≠ 0)
    (eb : mass (pickFrequency 0 g p) (fun _ => 1) = 8) :
    terminalPanel 16 26 0 (netComputed guide 0 22 0) false false g p ≤
      (closedOwner22 w.k (Paired.load p false) (pickFrequency 0 g p):ℚ) / ((2*payUnit22:ℕ):ℚ) := by
  refine (weightedMixed22 h hp eb mixedFees verifiedPrices).trans ?_
  refine (div_le_div_of_nonneg_right
    (add_le_add (mixedCharge22 _ _ _ _ _) (mixedCharge22 _ _ _ _ _)) (by norm_num)).trans ?_
  unfold closedOwner22
  push_cast
  apply le_of_eq
  ring
#print axioms mixedBound22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
