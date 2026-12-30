import Uniform2752LargeFirstReadExactNeed
import Uniform2752LargeFirstReadSieveProfiles
import Uniform2752LargeFirstReadSieveLevels

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Small.FirstBooks
open Reentry.LargePort.FirstCover
open Uniform2752InteriorBandSieveShortRef (capsOf)
open Uniform2752InteriorBandSieveUpperRef (small levels SCALE)

def signedCost (S : Finset Arc) : ℤ :=
  if S.card ≤ 5 ∧ (missing S).card ≤ 36 then need (capsOf 29 Q29.K) S
  else longCost (capsOf 29 Q29.K) (Small.eta (gaps S)) (missing S).card

theorem signed_eq (S : Finset Arc) :
    (signedCost S).toNat = Small.FirstLists.required Q29.K 29 S := by
  unfold signedCost Small.FirstLists.required
  split
  · rfl
  unfold longCost
  omega

variable {xs : List Arc} {r : ℕ}

theorem physical_tail (valid : Profile.Valid xs.toFinset) (nodup : xs.Nodup)
    (live : xs.length + (firstPlan 29 r).len xs ≤ 29) :
    let S := xs.toFinset
    let c := signedCost S
    let g := (missing S).card
    small 29 r S.card c g = some (tailAt r S.card g c ((firstPlan 29 r).len xs)) := by
  have size : xs.toFinset.card = xs.length := List.toFinset_card_of_nodup nodup
  have eq : (gaps xs.toFinset).card = 4 * (missing xs.toFinset).card := by
    rw [Nat.mul_comm]; exact depth_nine _
  have cost := (required29 valid nodup).trans (signed_eq _).symm
  dsimp only
  change xs.length + takeCount 29 r xs.length (gaps xs.toFinset).card (requiredCells 29 xs) ≤ 29 at live
  rw [cost,eq] at live
  have fit : (signedCost xs.toFinset).toNat ≤ 8*(29-xs.length) := by
    by_contra! excess
    rw [takeCount,if_pos excess] at live
    omega
  rw [size,small_eq (by omega) fit]
  simp only [firstPlan,eq,cost]

theorem physical_level (valid : Profile.Valid xs.toFinset) (nodup : xs.Nodup)
    (i t : ℕ) (hi : t ≤ (firstPlan 29 r).len xs) :
    let S := xs.toFinset
    let c := signedCost S
    let k := (firstPlan 29 r).len xs
    Small.levelValue r xs.length k (gaps S).card (requiredCells 29 xs) i t ≤
      ((levels i (tailAt r S.card (missing S).card c k)).getD
        (min 7 (i+t) - min 7 i) 0 : ℚ) / SCALE := by
  have eq : (gaps xs.toFinset).card = 4 * (missing xs.toFinset).card := by
    rw [Nat.mul_comm]; exact depth_nine _
  have cost := (required29 valid nodup).trans (signed_eq _).symm
  have ok : ∀ j < (firstPlan 29 r).len xs, 8*j < (signedCost xs.toFinset).toNat := by
    intro j hj
    rw [← cost]
    have h : (firstPlan 29 r).len xs = 0 ∨
        8*((firstPlan 29 r).len xs-1) < requiredCells 29 xs := take_legal _ _ _ _ _
    omega
  dsimp only
  rw [List.toFinset_card_of_nodup nodup,eq,cost]
  exact tail_price _ _ _ _ _ _ _ ok hi

#print axioms physical_tail
#print axioms physical_level
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
