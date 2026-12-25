import RetryWindowBounds

/-! §3.2. Thresholds at the two upper weights, on a grid with
131,072 attempts per unit. Smaller weights inherit the upper bounds
by monotonicity. The lower bounds only test the displayed table.
No claim that the candidate attains these weights. -/

namespace Uniform2752.RetryH
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 900000

def unit : ℕ := 131072
def target : ℚ := 1 / 2^395
def baseline : ℚ := 1 - 1/120000
def improved : ℚ := 1 - 1/81920

/-- Avoid forming the numerator and denominator of a power with
millions of factors. Round outwards at 128, 4096 and 131072. -/
private theorem block {p q y L U l u a b : ℚ} (pos : 0 ≤ p) (small : p ≤ y) (large : y ≤ q)
    (hl : 0 ≤ l) (ha : 0 ≤ a)
    (h₁ : l ≤ p^128) (h₂ : q^128 ≤ u)
    (g₁ : a ≤ l^32) (g₂ : u^32 ≤ b)
    (f₁ : L ≤ a^32) (f₂ : b^32 ≤ U) : L ≤ y^unit ∧ y^unit ≤ U := by
  have hn := pos.trans small
  have l₁ := h₁.trans (pow_le_pow_left₀ pos small 128)
  have u₁ := (pow_le_pow_left₀ hn large 128).trans h₂
  have l₂ := g₁.trans (pow_le_pow_left₀ hl l₁ 32)
  have u₂ := (pow_le_pow_left₀ (pow_nonneg hn _) u₁ 32).trans g₂
  rw [show unit = 128*32*32 by rfl,pow_mul,pow_mul]
  exact ⟨f₁.trans (pow_le_pow_left₀ ha l₂ 32),
    (pow_le_pow_left₀ (pow_nonneg (pow_nonneg hn _) _) u₂ 32).trans f₂⟩

theorem standard_unit :
    3353/10000 ≤ (baseline + 1/10^10)^unit ∧ (baseline + 1/10^10)^unit ≤ 3356/10000 := by
  apply block (p := baseline) (q := baseline + 1/10^10)
    (l := 9989338/10^7) (u := 998934/10^6) (a := 96643/10^5) (b := 96645/10^5)
  all_goals decide +kernel

theorem improved_unit {r : ℚ} (hr : 0 ≤ r) (le : r ≤ 1/10^10) :
    2018/10000 ≤ (improved+r)^unit ∧ (improved+r)^unit ≤ 202/1000 := by
  apply block (p := improved) (q := improved + 1/10^10)
    (l := 9984386/10^7) (u := 9984388/10^7) (a := 95122/10^5) (b := 95124/10^5)
  · decide +kernel
  · exact le_add_of_nonneg_right hr
  · exact add_le_add le_rfl le
  all_goals decide +kernel

/-- The weights of RetryH.tail. The exact H table permits 25 slots
at 2^25 attempts, also under the prefix-weighted interpretation. -/
theorem standard_iff (u k : ℕ) :
    H baseline (1/10^10) (unit*u) k ≤ target ↔ 251 ≤ u ∧ 25 ≤ k := by
  apply window (N := 250) (K := 24) (d := 120000/10^10)
    _ _ _ _ _ _ _ standard_unit.1 standard_unit.2
  all_goals decide +kernel

private theorem fresh {r : ℚ} {k : ℕ} (hr : 0 ≤ r) (le : r ≤ 1/10^10)
    (fail : target < (81920*r)^k)
    (pass : (202/1000)^172 + (81920*r)^(k+1) ≤ target) (u j : ℕ) :
    H improved r (unit*u) j ≤ target ↔ 172 ≤ u ∧ k+1 ≤ j := by
  have bounds := improved_unit hr le
  refine window (N := 171) (K := k) (d := 81920*r)
    (by decide +kernel) hr ((add_le_add le_rfl le).trans (by decide +kernel))
    (mul_nonneg (by decide) hr) ?_ ?_ (by decide +kernel)
    bounds.1 bounds.2 (by decide +kernel) fail pass u j
  · exact (mul_le_mul_of_nonneg_left le (by decide)).trans (by decide +kernel)
  · unfold improved
    ring

/-- Isolate the effect of changing just the non-skip floor. -/
theorem floor_iff (u k : ℕ) :
    H improved (1/10^10) (unit*u) k ≤ target ↔ 172 ≤ u ∧ 24 ≤ k :=
  fresh (k := 23) (by decide +kernel) le_rfl (by decide +kernel) (by decide +kernel) u k

theorem retry26_iff (u k : ℕ) :
    H improved (26/10^12) (unit*u) k ≤ target ↔ 172 ≤ u ∧ 21 ≤ k :=
  fresh (k := 20) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) u k

/-- A slightly larger retry allowance crosses a slot boundary. -/
theorem retry27_iff (u k : ℕ) :
    H improved (27/10^12) (unit*u) k ≤ target ↔ 172 ≤ u ∧ 22 ≤ k :=
  fresh (k := 21) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) u k

#print axioms standard_iff
#print axioms floor_iff
#print axioms retry26_iff
#print axioms retry27_iff
end Uniform2752.RetryH
