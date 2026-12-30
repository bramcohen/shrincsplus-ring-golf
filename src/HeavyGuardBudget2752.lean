import HeavyGuardInterior2752
import Uniform2752InteriorBandAllowances

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable {S : Finset Arc} {r : ℤ}

namespace Guard

def directCap (triple : Bool) (n : ℕ) : ℚ :=
  if n = 9 then (if triple then 15 else 403/15)
  else if n = 10 then (if triple then 10 else 22)
  else if triple then tripleDirect n else direct n

def interiorCap (triple : Bool) (n : ℕ) : ℚ :=
  if triple then 0 else if n = 9 then 0 else
    if n = 10 then 26 * (31/15) else 26 * Columns.rho n

def lateExtra (triple : Bool) (n : ℕ) : ℚ :=
  if 11 ≤ n ∧ n ≤ (if triple then 12 else 16) then 3 else 0

def addition (triple : Bool) (n : ℕ) : ℚ :=
  if n = 9 then (if triple then 15 else 27)
  else if n = 10 then (if triple then 3 else 63)
  else lateExtra triple n

def immediate (i n : ℕ) : ℚ :=
  (if n = i+11 then 3 else 0) + (if n = i+12 then 1 else 0)

theorem near_bound (triple : Bool) (i n : ℕ) (hi : i ≤ if triple then 1 else 5) :
    immediate i n ≤ lateExtra triple n + Frame.exitUnit triple n := by
  unfold immediate lateExtra Frame.exitUnit
  cases triple <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;>
    split_ifs <;> norm_num <;> omega

theorem table (triple : Bool) (n : ℕ) (lo : 9 ≤ n) (hi : n ≤ 19) :
    directCap triple n + interiorCap triple n + (lateExtra triple n + Frame.exitUnit triple n)
      ≤ Frame.allowance triple n + addition triple n := by
  cases triple <;> interval_cases n <;> decide +kernel

theorem price_bound (triple : Bool) (i n : ℕ) (hi : i ≤ if triple then 1 else 5)
    (lo : 9 ≤ n) (last : n ≤ 19) :
    directCap triple n + interiorCap triple n + immediate i n ≤
      Frame.allowance triple n + addition triple n :=
  (add_le_add le_rfl (near_bound triple i n hi)).trans (table triple n lo last)

theorem expired {n i a : ℕ} (hn : 20 ≤ n) (hi : i ≤ 8) (ha : a ≤ 5) :
    10 < n - 1 - i ∧ immediate a n = 0 := by
  exact ⟨by omega,by simp [immediate,show n ≠ a+11 by omega,show n ≠ a+12 by omega]⟩

end Guard

#print axioms Guard.near_bound
#print axioms Guard.table
#print axioms Guard.price_bound
#print axioms Guard.expired
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
