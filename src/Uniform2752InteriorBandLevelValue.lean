import Uniform2752InteriorBandRank

/-! Closed form of the rational levels of a small-site choice.
Use the grid endpoint R throughout, including the falling factor. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open Finset RootElim
set_option autoImplicit false

def fallNat (R n : ℕ) := ∏ j ∈ range n, (R-j)

def divisor (N : ℕ) := max 1 (N*26)

def rawNum (R m k N : ℕ) := fallNat R (m+k) * (3*N)^k

def rawDen (m k c : ℕ) := 2048^(m+k) * ∏ j ∈ range k, (c-8*j)

def levelValue (R m k N c i z : ℕ) : ℚ :=
  (rawNum R m k N : ℚ) / rawDen m k c *
    (Nat.choose (i+z) i * (k.descFactorial z : ℚ) * 1024^z) / (divisor N : ℚ)^z

theorem fall_le {r : ℚ} {R : ℕ} (up : r ≤ R) (n : ℕ) :
    Model.falling r 2048 n ≤ (fallNat R n : ℚ) / 2048^n := by
  unfold Model.falling fallNat
  rw [Nat.cast_prod]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine prod_le_prod (fun j _ => le_max_right _ _) fun j _ => ?_
  apply max_le _ (by positivity)
  have h : (R : ℚ) ≤ (↑(R-j) : ℚ) + j := by exact_mod_cast (show R ≤ R-j+j by omega)
  exact sub_le_iff_le_add.mpr (up.trans h)

theorem factors (N k z : ℕ) (hz : z ≤ k) (live : N = 0 → k = 0) :
    ((3:ℚ)*N)^(k-z) * (3*1024)^z * (divisor N : ℚ)^z =
      ((3:ℚ)*N)^k * 1024^z * 26^z := by
  by_cases h : N = 0
  · have e := live h
    subst k
    have : z = 0 := by omega
    simp [this]
  rw [divisor,max_eq_right (by omega : 1 ≤ N*26)]
  push_cast
  rw [show ((3:ℚ)*N)^k = (3*N)^(k-z) * (3*N)^z by
    rw [← pow_add,Nat.sub_add_cancel hz]]
  simp only [mul_pow]
  ring

#print axioms factors
#print axioms fall_le
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
