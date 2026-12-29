import Mathlib

/-! Uniform gap demand at depth nine. Take the largest known-site
count over all 28 possible starting dates separately for each depth. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
open Finset
set_option autoImplicit false

def cap (K : ℕ → ℕ) (q h : ℕ) :=
  (range 28).sup (fun j => K (j+10+h)) + q * (2^h - 1)

def demand (K : ℕ → ℕ) (q : ℕ) (images : ℕ → ℕ) :=
  (Icc 2 6).sup fun h => (images h - cap K q h + (2^h - 1)) / 2^h

theorem cap_spec {j : ℕ} (hj : j ≤ 27) (K : ℕ → ℕ) (q h : ℕ) :
    K (j+10+h) + q * 2^h ≤ cap K q h + q := by
  have k := le_sup (f := fun i => K (i+10+h)) (mem_range.mpr (show j < 28 by omega))
  have pow : 1 ≤ (2:ℕ)^h := Nat.one_le_pow h 2 (by decide)
  unfold cap
  rw [Nat.mul_sub, Nat.mul_one]
  have := Nat.mul_le_mul_left q pow
  rw [Nat.mul_one] at this
  omega

theorem demand_le {j q blocked : ℕ} {K images : ℕ → ℕ} (hj : j ≤ 27)
    (cells : ∀ h, 2 ≤ h → h ≤ 6 →
      images h + q ≤ K (j+10+h) + q * 2^h + 2^h * blocked) :
    demand K q images ≤ blocked := by
  rw [demand,Finset.sup_le_iff]
  intro h hh
  obtain ⟨lo,hi⟩ := mem_Icc.mp hh
  have := cells h lo hi
  have bound := cap_spec hj K q h
  have p : 0 < (2:ℕ)^h := by positivity
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul p, Nat.succ_mul, Nat.mul_comm blocked]
  omega

#print axioms demand_le
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
