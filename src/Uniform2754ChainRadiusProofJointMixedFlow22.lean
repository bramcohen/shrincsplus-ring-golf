import Uniform2754ChainRadiusProofJointHotPaid
import Uniform2754ChainRadiusProofJointBulk
import Uniform2754ChainRadiusProofJointAllStays22
import Uniform2754ChainRadiusProofJointMixedProof22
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
open MenuDP
open Bands.Cohorts.ChainRim.Adjusted.Tight
set_option maxHeartbeats 490000
set_option maxRecDepth 34000
set_option exponentiation.threshold 1500000

variable {ratio : ℕ}

theorem mixedRatio22 (hh : Ratio22 m ratio) (unit s p D A t k : ℕ) (bit : Bool) (hd : D ≤ 8) :
    directTable unit 22 0 m s 8 A p t bit D k * 1000000 ≤
      directTable unit 22 0 {0} s 8 A p t bit D k * ratio := by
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



abbrev MixedGrid := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def WeightedPrices (W : MixedGrid) := ∀ s ≤ 14, ∀ p ≤ 6, ∀ D, 2 ≤ D → D ≤ 8-p →
  ∀ y ≤ p, ∀ γ ≤ 8-p-D,
    _root_.RadiusMini.Mixed.validate s p D y γ (W s p D y γ)

def blendedPrice (W : MixedGrid) (m : Mask) (s A p t : ℕ) : Channel :=
  fun bit D k =>
    if D ≤ 1 then 0 else
      ((W s p D (if bit then t else t-1) (A-t-k) * multiplier m : ℕ):ℚ) /
        (((1000000:ℕ) * 2^320:ℕ):ℚ)

theorem applyRatio {a b x r c : ℕ} (ha : a * 1000000 ≤ b*r)
    (hb : b * 2^320 ≤ x*c) (hc : 0 < (c:ℚ)) :
    (a:ℚ) / c ≤ ((x*r:ℕ):ℚ) / (((1000000:ℕ)*2^320:ℕ):ℚ) := by
  rw [div_le_div_iff₀ hc (by positivity)]
  rw [←Nat.cast_mul,←Nat.cast_mul]
  apply Nat.cast_le.mpr
  rw [←mul_assoc,mul_right_comm x]
  exact (Nat.mul_le_mul_right _ ha).trans
    ((mul_right_comm b r _).le.trans (Nat.mul_le_mul_right r hb))

theorem blendedRow {s A p t D k : ℕ} (bit : Bool)
    (lim : s ≤ 14) (hp : p ≤ 8) (ht : t ≤ p) (hd : D ≤ 8-p) (hk : k ≤ D)
    (hot : t+k ≤ A) (cold : A+(p-t)+(D-k) ≤ 8)
    {W : MixedGrid} (paid : WeightedPrices W) :
    numericTable (2^500) 22 0 m s 8 A p t bit D k ≤ blendedPrice W m s A p t bit D k := by
  simp only [numericTable,blendedPrice]
  have hh : Ratio22 m (multiplier m) :=
    fun big x h hx hp => costLe22 m big (slotPosition m) (placeSlot m) x h hx hp
  split
  · rename_i h
    have a := mixedRatio22 hh (2^500) s p D A t k bit (by omega)
    have z : directTable (2^500) 22 0 {0} s 8 A p t bit D k = 0 := by
      simp only [directTable,directRow,dotDigit,emptyGroup22 _ _ h,zero_mul,sum_const_zero,mul_zero]
    rw [z,zero_mul] at a
    have e : directTable (2^500) 22 0 m s 8 A p t bit D k = 0 := by omega
    rw [e,Nat.cast_zero,zero_div] <;> exact le_rfl
  rename_i h
  have hpos : 0 < (common (2^500) 22 : ℚ) := by
    unfold common Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator MenuDP.precision
    positivity
  exact applyRatio (mixedRatio22 hh (2^500) s p D A t k bit (by omega))
    (Long.mixedAt22 s p D A t k (W s p D (if bit then t else t-1) (A-t-k)) bit lim ht hk hot cold
      (paid s lim p (by omega) D (by omega) hd (if bit then t else t-1) (by split <;> omega)
        (A-t-k) (by omega))) hpos

def blendedQuote (W : MixedGrid) (freq : Code → ℕ) : Stack :=
  fun m _ s => if s ≤ 14 then max 0 (lookup 8 (mass freq (fun c => c.2.2.2)) freq
    (blendedPrice W m s (mass freq (fun c => c.2.2.2)))) else 0

theorem weightedProfile {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (ok : Possible 22 0 w E L freq) (eb : mass freq (fun _ => 1) = 8)
    {W : MixedGrid} (paid : WeightedPrices W) :
    ValidCell 22 16 0 false false (E+L) freq (blendedQuote W freq) := by
  intro m hm t s
  constructor
  · unfold blendedQuote
    split
    · exact le_max_left ..
    exact le_rfl
  intro μ offer
  have hn : (Partial.due false 0 m).card = 0 := by rw [noDue22];rfl
  simp only [offeredAt,eb,hn] at offer
  have hs : s ≤ 14 := by omega
  have e : μ=0 := by omega
  subst μ
  let A := mass freq (fun c => c.2.2.2)
  have ha : A ≤ 8 := by
    have h : A = tierSize freq 1 := by simp [A,mass,tierSize,ten,tier]
    have := sizes freq
    omega
  let M := tableDefault 22 0 m s 0 8 A
  rw [blendedQuote,if_pos hs,shareTable ok (by decide) 16 m s 0 8 A eb rfl (by omega) M]
  refine le_max_of_le_right (reachableLookup (A:=A) freq (by omega) eb rfl ?_)
  intro p hp t ht bit D hd k hk hot cold
  exact (oneDirect (n:=22) (d:=0) (u:=16) (m:=m) (b:=8) (s:=s) (p:=p) (t:=t) (bit:=bit) (D:=D) (k:=k) (by decide) (by decide) (eligible22 m hm) (by omega) ha hp ht hd M).trans
    (blendedRow bit hs hp ht hd hk hot cold paid)
#print axioms weightedProfile
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
