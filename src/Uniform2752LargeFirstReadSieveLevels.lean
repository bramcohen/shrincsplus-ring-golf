import Uniform2752LargeFirstReadSieveLow
import Uniform2752LargeFirstReadSieveTail

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveUpperRef (SCALE CUT levelsTop levelsLow levels)
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
variable {r m k N c i z a b : ℕ}

open Uniform2752InteriorBandSieveUpperRef (falling)

theorem falling_eq (R n : ℕ) : Uniform2752InteriorBandSieveUpperRef.falling R n = fallNat R n := by
  induction n with
  | zero => simp [fallNat]; rfl
  | succ n ih =>
    change Uniform2752InteriorBandSieveUpperRef.falling R n * (R-n) = _
    rw [ih,fallNat,fallNat,prod_range_succ]

theorem tail_price (R m g k i t : ℕ) (c : ℤ) (legal : ∀ j < k, 8*j < c.toNat)
    (hi : t ≤ k) :
    levelValue R m k (4*g) c.toNat i t ≤
      ((levels i (tailAt R m g c k)).getD (min 7 (i+t) - min 7 i) 0 : ℚ) / SCALE := by
  have h := low_price CUT (init_cell (R := R) (m := m) (N := 4*g) (i := i) legal)
    (by unfold CUT; omega) (Nat.zero_le _) t (Nat.zero_le _) hi
  unfold levels tailAt
  rw [falling_eq,show min 7 (i+t) - min 7 i = min t (7-i)-0 by omega]
  exact h

#print axioms tail_price
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
