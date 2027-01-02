import Uniform2752LargeFirstReadSieveSplit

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

namespace Column

variable {q : ℕ} {d : Menu} {r col i : ℕ} {xs : Finset Arc → List Arc}

theorem Listed.selected (lo : 29 ≤ q) (hiq : q ≤ 45) (a : Listed q d r col xs) (z : ℕ)
    (edge : Fin i → Fin 3 → Fin 33 → ℚ) (u : Fin i → ℚ)
    (nn : ∀ j g x, 0 ≤ edge j g x) (un : ∀ j, 0 ≤ u j)
    (cap : ∀ j g, ∑ x, edge j g x ≤ units g * u j) :
    (Nat.choose (i+z) i : ℚ) *
      (∑ p ∈ d.picks i, (∏ j, edge j (age (p.2 j)) (p.2 j).2) * purchase q (xs p.1) r z) ≤
      (columnPrices q r col (min 7 (i+z)) i).bill * 26^(i+z) * ∏ j, u j := by
  have h := by_age q d r col (min 7 (i+z)) a.valid
    (fun S => (Nat.choose (i+z) i : ℚ) * purchase q (xs S) r z / 26^(i+z))
    (a.paid lo hiq z) edge u nn un cap
  rw [mul_right_comm _ ((26:ℚ)^(i+z))]
  apply (div_le_iff₀ (by positivity : (0:ℚ) < 26^(i+z))).mp
  refine le_trans (le_of_eq ?_) h
  rw [mul_sum,sum_div]
  exact sum_congr rfl fun p _ => by ring

#print axioms Listed.selected
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
