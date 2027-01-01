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

def signedCost (q : ℕ) (S : Finset Arc) : ℤ :=
  if S.card ≤ 5 ∧ (missing S).card ≤ 36 then need (capsOf q (FirstBooks.K q)) S
  else longCost (capsOf q (FirstBooks.K q)) (Small.eta (gaps S)) (missing S).card

theorem signed_eq (q : ℕ) (S : Finset Arc) :
    (signedCost q S).toNat = Small.FirstLists.required (FirstBooks.K q) q S := by
  unfold signedCost Small.FirstLists.required
  split
  · rfl
  unfold longCost
  omega

variable {q : ℕ} {xs : List Arc} {r : ℕ}

theorem physical_tail (lo : 29 ≤ q) (hi : q ≤ 45) (valid : Profile.Valid xs.toFinset)
    (nodup : xs.Nodup) (live : xs.length + (firstPlan q r).len xs ≤ q) :
    let S := xs.toFinset
    let c := signedCost q S
    let g := (missing S).card
    small q r S.card c g = some (tailAt r S.card g c ((firstPlan q r).len xs)) := by
  have size : xs.toFinset.card = xs.length := List.toFinset_card_of_nodup nodup
  have eq : (gaps xs.toFinset).card = 4 * (missing xs.toFinset).card := by
    rw [Nat.mul_comm]; exact depth_nine _
  have cost := (requiredQ q lo hi valid nodup).trans (signed_eq q _).symm
  dsimp only
  change xs.length + takeCount q r xs.length (gaps xs.toFinset).card (requiredCells q xs) ≤ q at live
  rw [cost,eq] at live
  have fit : (signedCost q xs.toFinset).toNat ≤ 8*(q-xs.length) := by
    by_contra! excess
    rw [takeCount,if_pos excess] at live
    omega
  rw [size,small_eq (by omega) fit]
  simp only [firstPlan,eq,cost]

theorem physical_level (lo : 29 ≤ q) (hi : q ≤ 45) (valid : Profile.Valid xs.toFinset)
    (nodup : xs.Nodup) (i t : ℕ) (ht : t ≤ (firstPlan q r).len xs) :
    let S := xs.toFinset
    let c := signedCost q S
    let k := (firstPlan q r).len xs
    Small.levelValue r xs.length k (gaps S).card (requiredCells q xs) i t ≤
      ((levels i (tailAt r S.card (missing S).card c k)).getD
        (min 7 (i+t) - min 7 i) 0 : ℚ) / SCALE := by
  have eq : (gaps xs.toFinset).card = 4 * (missing xs.toFinset).card := by
    rw [Nat.mul_comm]; exact depth_nine _
  have cost := (requiredQ q lo hi valid nodup).trans (signed_eq q _).symm
  have ok : ∀ j < (firstPlan q r).len xs, 8*j < (signedCost q xs.toFinset).toNat := by
    intro j hj
    rw [← cost]
    have h : (firstPlan q r).len xs = 0 ∨
        8*((firstPlan q r).len xs-1) < requiredCells q xs := take_legal _ _ _ _ _
    omega
  dsimp only
  rw [List.toFinset_card_of_nodup nodup,eq,cost]
  exact tail_price _ _ _ _ _ _ _ ok ht

#print axioms physical_tail
#print axioms physical_level
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
