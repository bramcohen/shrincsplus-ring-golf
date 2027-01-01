import Uniform2752LargeFirstReadSieveLong

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

theorem column_item {xs : List Arc} {r i z : ℕ}
    (valid : Profile.Valid xs.toFinset) (nodup : xs.Nodup)
    (live : xs.length + (firstPlan 29 r).len xs ≤ 29)
    (skip : ¬ (xs.toFinset.card = 3 ∧ (missing xs.toFinset).card = 0))
    (hz : z ≤ (firstPlan 29 r).len xs)
    {u : Fin i → Arc} {R : Finset Arc} (del : Deletes R (xs.toFinset,u)) :
    Family.premium xs.toFinset * gridCharge xs r i z ≤
      (columnPrices r (Profile.col xs.toFinset) (min 7 (i+z)) i).rate R
        (code (xs.toFinset,u)).1 := by
  have size : xs.toFinset.card ≤ 29 := by
    rw [List.toFinset_card_of_nodup nodup]
    omega
  have hi : i ≤ xs.toFinset.card := by
    have eq : R.card + i = xs.toFinset.card := (remains del valid).size
    omega
  refine Prices.item _ del valid size skip (capsOf 29 Q29.K) _ ?_ ?_
  · exact fun sm gap k _ col entry => short_charge valid nodup live hz hi sm gap k col entry
  exact long_charge valid nodup live hz skip

#print axioms column_item
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
