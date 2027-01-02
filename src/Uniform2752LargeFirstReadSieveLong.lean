import Uniform2752LargeFirstReadSievePrices
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

variable {q : ℕ} {xs : List Arc} {r i z : ℕ}

def gridCharge (q : ℕ) (xs : List Arc) (r i z : ℕ) : ℚ :=
  Small.levelValue r xs.length ((firstPlan q r).len xs) (gaps xs.toFinset).card
    (requiredCells q xs) i z / 26^i

theorem short_charge (lo : 29 ≤ q) (hiq : q ≤ 45) (valid : Profile.Valid xs.toFinset)
    (nodup : xs.Nodup) (live : xs.length + (firstPlan q r).len xs ≤ q)
    (hz : z ≤ (firstPlan q r).len xs) (hi : i ≤ xs.toFinset.card)
    (sm : xs.toFinset.card ≤ 5) (gap : (missing xs.toFinset).card ≤ 36)
    (k : BinKey) (col : k.2.2.2.1 = Profile.col xs.toFinset)
    (entry : (xs.toFinset.card,(missing xs.toFinset).card,need (capsOf q (FirstBooks.K q)) xs.toFinset)
      ∈ menuOf (capsOf q (FirstBooks.K q)) k) :
    (k.2.2.2.2 : ℚ) / 91 * gridCharge q xs r i z ≤
      (columnPrices q r (Profile.col xs.toFinset) (min 7 (i+z)) i).short k := by
  have eq := physical_tail lo hiq valid nodup live
  rw [show need (capsOf q (FirstBooks.K q)) xs.toFinset = signedCost q xs.toFinset from
    (if_pos (And.intro sm gap)).symm] at entry
  have bound := menu_price (i := i) (j := min 7 (i+z)-i) entry eq
    (by unfold CUT; omega)
  have charge := physical_level lo hiq valid nodup i z hz
  rw [show min 7 i = i by omega] at charge
  simp only [columnPrices,if_pos (show k.2.2.2.1 = Profile.col xs.toFinset ∧
    i ≤ 5 ∧ i ≤ min 7 (i+z) from ⟨col,by omega,by omega⟩)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_div_of_nonneg_right (charge.trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr bound) (Nat.cast_nonneg _))) (by positivity)
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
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
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
