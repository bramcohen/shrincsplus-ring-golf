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

private theorem minList_size :
    (Uniform2752InteriorBandSieveRef.minList 0 0 false).all (fun x => decide (x.1 ≤ 33)) = true := by
  decide +kernel

theorem valid_card_le_33 {S : Finset Arc} (valid : Profile.Valid S) : S.card ≤ 33 := by
  have h := supported valid
  rw [Uniform2752InteriorBandSieveRef.minimal] at h
  have hmem : (S.card, (missing S).card, Profile.tag Direct.far S, Profile.tag Direct.near S,
      (Profile.early S).val) ∈ Uniform2752InteriorBandSieveRef.minList 0 0 false :=
    List.count_pos_iff.mp (Nat.pos_of_ne_zero h)
  exact of_decide_eq_true (List.all_eq_true.mp minList_size _ hmem)

theorem column_item {q : ℕ} {xs : List Arc} {r i z : ℕ}
    (lo : 29 ≤ q) (hiq : q ≤ 45)
    (valid : Profile.Valid xs.toFinset) (nodup : xs.Nodup)
    (live : xs.length + (firstPlan q r).len xs ≤ q)
    (skip : ¬ (xs.toFinset.card = 3 ∧ (missing xs.toFinset).card = 0))
    (hz : z ≤ (firstPlan q r).len xs)
    {u : Fin i → Arc} {R : Finset Arc} (del : Deletes R (xs.toFinset,u)) :
    Family.premium xs.toFinset * gridCharge q xs r i z ≤
      (columnPrices q r (Profile.col xs.toFinset) (min 7 (i+z)) i).rate R
        (code (xs.toFinset,u)).1 := by
  have size : xs.toFinset.card ≤ min q 33 := by
    have hq : xs.toFinset.card ≤ q := by
      rw [List.toFinset_card_of_nodup nodup]
      omega
    exact le_min hq (valid_card_le_33 valid)
  have hi : i ≤ xs.toFinset.card := by
    have eq : R.card + i = xs.toFinset.card := (remains del valid).size
    omega
  refine Prices.item _ del valid size skip (capsOf q (FirstBooks.K q)) _ ?_ ?_
  · exact fun sm gap k _ col entry => short_charge lo hiq valid nodup live hz hi sm gap k col entry
  exact long_charge lo hiq valid nodup live hz skip

#print axioms valid_card_le_33
#print axioms column_item
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
