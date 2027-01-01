import Uniform2752LargeFirstReadSieveFront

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

open Uniform2752InteriorBandSieveUpperRef (upperRef)
namespace Column

theorem bill_nn (q r col h i : ℕ) : 0 ≤ (columnPrices q r col h i).bill := by
  let b := columnPrices q r col h i
  unfold Prices.bill
  refine add_nonneg (sum_nonneg fun k hk =>
    mul_nonneg (Nat.cast_nonneg _) (b.short_nn k hk)) ?_
  exact sum_nonneg fun k hk => sum_nonneg fun l _ =>
    mul_nonneg (by positivity) (b.long_nn k hk l)

def allowance (q r first z n i : ℕ) : ℚ :=
  if i < 1 + min q 33 then ∑ f ∈ (range 3).filter (min first 2 ≤ ·),
    (columnPrices q r (7*f+z) (min 7 n) i).bill else 0

theorem allowance_sum (q r first z n : ℕ) (lo : 29 ≤ q) (hz : z < 7) :
    ∑ i ∈ range (n+1), allowance q r first z n i ≤
      ((upperRef q r first false (FirstBooks.K q)).getD z 0 : ℚ) / SCALE := by
  refine le_trans ?_ (front q r first z _ lo hz (min_le_left 7 n))
  rw [sum_comm (s := (range 3).filter (min first 2 ≤ ·))]
  unfold allowance
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => sum_nonneg fun f _ => bill_nn q _ _ _ _)
  exact fun i hi => mem_range.mpr (mem_filter.mp hi).2

theorem subsets {X : Type} (K : Finset X) (q r first z : ℕ) (lo : 29 ≤ q) (hz : z < 7)
    (charge : Finset X → ℚ) (u : X → ℚ) (nn : ∀ x, 0 ≤ u x)
    (bound : ∀ W ⊆ K, (K.card.choose W.card : ℚ) * charge W ≤
      allowance q r first z K.card W.card * (∏ x ∈ K, 26 * u x)) :
    ∑ W ∈ K.powerset, charge W ≤
      ((upperRef q r first false (FirstBooks.K q)).getD z 0 : ℚ) / SCALE * ∏ x ∈ K, 26 * u x := by
  let g := fun i => allowance q r first z K.card i * (∏ x ∈ K, 26 * u x) /
    (K.card.choose i : ℚ)
  have each (W : Finset X) (h : W ∈ K.powerset) : charge W ≤ g W.card := by
    have sub := mem_powerset.mp h
    have p : (0:ℚ) < K.card.choose W.card := by exact_mod_cast Nat.choose_pos (card_le_card sub)
    exact (le_div_iff₀ p).mpr ((mul_comm ..).le.trans (bound W sub))
  refine (sum_le_sum each).trans ?_
  rw [sum_powerset_apply_card]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (allowance_sum q r first z K.card lo hz)
    (prod_nonneg fun x _ => mul_nonneg (by norm_num) (nn x)))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have p : (0:ℚ) < K.card.choose i := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [nsmul_eq_mul]
  unfold g
  exact le_of_eq (by field_simp)

#print axioms subsets
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
