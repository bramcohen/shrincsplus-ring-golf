import Uniform2752LargeFirstReadSievePrices
import Uniform2752InteriorBandRoundPrice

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

open Uniform2752InteriorBandSieveUpperRef (ceildiv T)
open Uniform2752InteriorBandSieveBinsRef (FAR NEAR)
namespace Column

def scaled (i n : ℕ) : ℚ := (n : ℚ) / (91 * 26^i) / SCALE

theorem scaled_mono {a b : ℕ} (i : ℕ) (h : a ≤ b) : scaled i a ≤ scaled i b :=
  div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr h)
    (by positivity)) (Nat.cast_nonneg _)

theorem scaled_sum {α : Type} (i : ℕ) (J : Finset α) (f : α → ℕ) :
    scaled i (∑ a ∈ J, f a) = ∑ a ∈ J, scaled i (f a) := by
  rw [scaled,Nat.cast_sum,sum_div,sum_div]
  rfl

theorem scaled_round (i n : ℕ) :
    scaled i n ≤ (ceildiv n (FAR * NEAR * T^i) : ℚ) / SCALE := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := Later.Fees.round_up n (91*26^i) (by positivity)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat] at h
  exact h

theorem sum_list {α : Type} [DecidableEq α] (L : List α) (f : α → ℕ) :
    ∑ a ∈ L.toFinset, f a ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases hit : a ∈ L.toFinset
    · rw [insert_eq_of_mem hit]
      exact ih.trans (Nat.le_add_left _ _)
    rw [sum_insert hit]
    exact Nat.add_le_add_left ih _

theorem range_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
  rw [← List.sum_toFinset f List.nodup_range,List.toFinset_range]

#print axioms scaled_round
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
