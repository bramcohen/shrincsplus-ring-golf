import Uniform2752LargeFirstReadRouteTriples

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

open Uniform2752InteriorBandSieveUpperRef (B upperRef)
namespace Column

theorem rounded_three (r : ℕ) :
    (Small.fallNat r 3 : ℚ) / 2048^3 ≤ (tripleBase r : ℚ) / SCALE := by
  have h := Later.Fees.round_up (r*(r-1)*(r-2)*SCALE) (B^3) (by unfold B; positivity)
  have e : Small.fallNat r 3 = r*(r-1)*(r-2) := by
    simp [Small.fallNat,prod_range_succ]
  rw [e,le_div_iff₀ (by unfold SCALE; positivity),div_mul_eq_mul_div,← Nat.cast_mul]
  rw [Nat.cast_pow,B,Nat.cast_ofNat] at h
  exact h

theorem three_sum (q : ℕ) (k : Fin 3) (r j z : ℕ) (D : Finset (List Arc))
    (sub : D ⊆ allowedThree k j z) (pay : List Arc → ℚ)
    (each : ∀ xs ∈ D, pay xs ≤ (Small.fallNat r 3 : ℚ) / 2048^3) :
    ∑ xs ∈ D, pay xs ≤ ((upperRef q r (6-k.val-j) true (FirstBooks.K q)).getD z 0 : ℚ) / SCALE := by
  refine (sum_le_sum (fun xs hx => (each xs hx).trans (rounded_three r))).trans ?_
  rw [sum_const,nsmul_eq_mul,← three_front q k,Nat.cast_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (by positivity)

#print axioms three_sum
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
