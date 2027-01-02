import Uniform2752LargeFirstReadSievePrices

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

#print axioms short_charge
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
