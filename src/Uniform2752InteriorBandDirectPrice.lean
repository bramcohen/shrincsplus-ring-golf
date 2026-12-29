import Uniform2752InteriorBandDirectSet

/-! Endpoint surcharges are expressed as a ratio of small natural
numbers. Check the pointwise bounds before summing over donors. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

def base (x : Arc) : ℕ := if far x then 13 else if near x then 7 else 1
def divisor (x : Arc) : ℕ :=
  if far x then max 13 (2^(x.1.val+2)-1)
  else if near x then max 7 (2^(x.1.val+1)-1) else 1

def surcharge (x : Arc) : ℚ := (divisor x : ℚ) / base x
def raw (n : ℕ) (x : Arc) := 2^(12+x.1.val-n) - 1
def price (n : ℕ) (x : Arc) : ℚ := (raw n x : ℚ) / surcharge x

theorem positive (x : Arc) : 0 < base x ∧ base x ≤ divisor x := by
  unfold base divisor
  split_ifs <;> omega

theorem surcharge_ge (x : Arc) : 1 ≤ surcharge x := by
  have p : (0:ℚ) < base x := by exact_mod_cast (positive x).1
  rw [surcharge,le_div_iff₀ p,one_mul]
  exact_mod_cast (positive x).2

theorem price_le {x : Arc} {n a b : ℕ} (b0 : 0 < b)
    (bound : raw n x * base x * b ≤ a * divisor x) :
    price n x ≤ (a : ℚ) / b := by
  have p : (0:ℚ) < divisor x := by exact_mod_cast (positive x).1.trans_le (positive x).2
  rw [price,surcharge,div_div_eq_mul_div,div_le_div_iff₀ p (by exact_mod_cast b0)]
  exact_mod_cast bound

theorem ten_cap : ∀ x ∈ donors, far x → raw 10 x * base x * 1 ≤ 13 * divisor x := by
  decide +kernel

theorem eleven_cap : ∀ x ∈ donors,
    raw 11 x * base x * 1 ≤ (if 2 ≤ x.1.val then 7 else 3) * divisor x := by
  decide +kernel

theorem endpoint_cap : ∀ n ∈ Icc 12 16, ∀ x ∈ donors,
    (far x → raw n x * base x * 127 ≤ ((2^(17-n)-1) * 13) * divisor x) ∧
    (near x → raw n x * base x * 63 ≤ ((2^(17-n)-1) * 7) * divisor x) := by
  decide +kernel

#print axioms price_le
#print axioms endpoint_cap
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
