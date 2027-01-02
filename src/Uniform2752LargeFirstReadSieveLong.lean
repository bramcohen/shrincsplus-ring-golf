import Uniform2752LargeFirstReadSieveShort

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

variable {q : ℕ} {xs : List Arc} {r i z : ℕ}

theorem long_charge (lo : 29 ≤ q) (hiq : q ≤ 45) (valid : Profile.Valid xs.toFinset)
    (nodup : xs.Nodup) (live : xs.length + (firstPlan q r).len xs ≤ q)
    (hz : z ≤ (firstPlan q r).len xs)
    (skip : ¬ (xs.toFinset.card = 3 ∧ (missing xs.toFinset).card = 0))
    (big : ¬ (xs.toFinset.card ≤ 5 ∧ (missing xs.toFinset).card ≤ 36))
    (l : ℕ) (low : l ≤ (missing xs.toFinset).card)
    (zero : i = 0 → l = (missing xs.toFinset).card) :
    gridCharge q xs r i z ≤ (columnPrices q r (Profile.col xs.toFinset) (min 7 (i+z)) i).long
      (xs.toFinset.card,endsOf xs.toFinset,Profile.col xs.toFinset) l := by
  let S := xs.toFinset
  let P := profilesFor q r (capsOf q (FirstBooks.K q)) S.card (endsOf S)
  let s := tailAt r S.card (missing S).card (signedCost q S) ((firstPlan q r).len xs)
  have mem : (missing S).card ∈ Uniform2752InteriorBandSieveBinsRef.gapList
      S.card (endsOf S) := gap_mem valid skip
  have entry : ((missing S).card,s) ∈ P := by
    refine profile_iff.mpr ⟨?_,mem,big,?_⟩
    · rw [show S.card = xs.length from List.toFinset_card_of_nodup nodup]
      omega
    have e : Small.eta (gaps S) = endsOf S := Profile.ends valid.2.1
    have cost : signedCost q S = longCost (capsOf q (FirstBooks.K q)) (endsOf S) (missing S).card := by
      rw [signedCost,if_neg big,e]
    rw [← cost]
    exact physical_tail lo hiq valid nodup live
  have hit : P.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem entry)
  have stop := low.trans (key_range mem).2
  have lt : min i CUT ≤ min 7 (i+z) := by unfold CUT; omega
  have bound : (levels i s).getD (min 7 (i+z) - min 7 i) 0 ≤
      longCell q r i (min 7 (i+z)) S.card (endsOf S) l := by
    unfold longCell
    simp only [show (profilesFor q r (capsOf q (FirstBooks.K q)) S.card (endsOf S)).isEmpty = false from hit,
      Bool.false_eq_true,if_false,bestCell]
    by_cases del : i = 0
    · subst i
      rw [if_pos rfl,zero rfl,best_zero entry]
      exact le_rfl
    rw [if_neg del,Nat.min_comm 7 i]
    exact best_price entry low i _ (by unfold CUT; omega)
  simp only [columnPrices]
  rw [if_pos ⟨trivial,lt,stop⟩]
  exact div_le_div_of_nonneg_right ((physical_level lo hiq valid nodup i z hz).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr bound) (Nat.cast_nonneg _))) (by positivity)

#print axioms long_charge
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
