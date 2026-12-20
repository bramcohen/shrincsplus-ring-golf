import Uniform2754ChainWarmProofTraceShadowRun
import Mathlib.Data.Nat.Choose.Sum

namespace WarmCore.Intake.Shadow
open Finset

namespace Convolution

/-- Reverse the factorial-weighted coefficients. The output degree then
decreases by one for every overlap. -/
def packed (B N : ℕ) (K : ℕ → ℕ) : ℕ :=
  ∑ d ∈ range (N+1), K d * d.factorial * B^(N-d)

def coeff (N j : ℕ) (K : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ d ∈ range (N+1), ∑ l ∈ range (j+1),
    if i = N-d+l then K d * d.factorial * j.choose l else 0

theorem product (B N j : ℕ) (K : ℕ → ℕ) :
    packed B N K * (B+1)^j =
      ∑ i ∈ range (N+j+1), coeff N j K i * B^i := by
  unfold packed coeff
  rw [add_pow]
  simp only [one_pow, mul_one, sum_mul]
  rw [sum_comm (s := range (N+j+1))]
  apply sum_congr rfl
  intro d hd
  rw [mul_sum, sum_comm (s := range (N+j+1))]
  apply sum_congr rfl
  intro l hl
  have h : N-d+l < N+j+1 := by have := mem_range.mp hl; omega
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_range, if_pos h, pow_add, Nat.cast_id]
  ring

private theorem term (N d j v drop : ℕ) (hd : d ≤ N) (hv : v ≤ N)
    (z : ℕ) (a : ℚ) :
    (v.factorial : ℚ) * (∑ l ∈ range (d+1),
      if drop + v = drop + d - l then
        (z : ℚ) * ((d.choose l * j.choose l * l.factorial : ℕ) : ℚ) * a
      else 0) =
    ((∑ l ∈ range (j+1),
      if N-v = N-d+l then z * d.factorial * j.choose l else 0 : ℕ) : ℚ) * a := by
  by_cases h : v ≤ d
  · have h1 : ∀ l ∈ range (d+1), (drop + v = drop + d - l) ↔ l = d-v := by
      intro l hl
      have := mem_range.mp hl
      omega
    have h2 : ∀ l, (N-v = N-d+l) ↔ l = d-v := by intro l; omega
    rw [sum_congr rfl (g := fun l => if l = d-v then
      (z : ℚ) * ((d.choose l * j.choose l * l.factorial : ℕ) : ℚ) * a else 0)
      (fun l hl => if_congr (h1 l hl) rfl rfl)]
    simp only [h2, sum_ite_eq', mem_range, if_pos (show d-v < d+1 by omega)]
    split
    · have hfac := Nat.choose_mul_factorial_mul_factorial (show d-v ≤ d by omega)
      rw [show d-(d-v) = v by omega] at hfac
      rw [← hfac]
      push_cast
      ring
    · rw [Nat.choose_eq_zero_of_lt (show j < d-v by omega)]
      simp
  · rw [sum_eq_zero (s := range (d+1)), sum_eq_zero (s := range (j+1))]
    · simp
    · intro l _
      rw [if_neg (by omega)]
    · intro l hl
      have := mem_range.mp hl
      rw [if_neg (by omega)]

theorem scaled {r : ℕ} (N : ℕ) (e : Edge r) (K : ℕ → ℕ) {v : ℕ} (hv : v ≤ N) :
    (v.factorial : ℚ) * pushK N e (fun d => K d) (e.drop + v) =
      (coeff N e.j K (N-v) : ℚ) * e.scale := by
  unfold pushK coeff
  rw [mul_sum, Nat.cast_sum, sum_mul]
  exact sum_congr rfl fun d hd => term N d e.j v e.drop (by simpa using hd) hv (K d) e.scale

private theorem read {n B i : ℕ} (f : ℕ → ℕ) (hi : i < n)
    (hf : ∀ k < n, f k < B) :
    (∑ k ∈ range n, f k * B^k) / B^i % B = f i := by
  induction i generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [sum_range_succ', pow_zero, Nat.div_one, mul_one, add_comm]
      simp only [pow_succ, ← mul_assoc, ← sum_mul]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf 0 (by omega))]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h0 := hf 0 (by omega)
      rw [sum_range_succ', pow_zero, mul_one, add_comm, pow_succ', ← Nat.div_div_eq_div_mul]
      simp only [pow_succ, ← mul_assoc, ← sum_mul]
      rw [mul_comm _ B, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h0, zero_add]
      exact ih (fun k => f (k+1)) (by omega) (fun k hk => hf (k+1) (by omega))

/-- One bound at radix one excludes all carries in the product. -/
theorem digit {B N j : ℕ} (K : ℕ → ℕ) (cap : packed 1 N K * 2^j < B)
    {i : ℕ} (hi : i ≤ N+j) :
    (packed B N K * (B+1)^j) / B^i % B = coeff N j K i := by
  rw [product]
  apply read _ (by omega)
  intro k hk
  have h := product 1 N j K
  simp only [one_pow, mul_one, show (1:ℕ)+1 = 2 by rfl] at h
  rw [h] at cap
  exact lt_of_le_of_lt (single_le_sum (f := coeff N j K)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)) cap

/-- All outputs above the edge's drop are digits of a single product,
with the factorial scale and the common edge price applied separately. -/
theorem packed_push {r B N : ℕ} (e : Edge r) (K : ℕ → ℕ)
    (cap : packed 1 N K * 2^e.j < B) {v : ℕ} (hv : v ≤ N) :
    (v.factorial : ℚ) * pushK N e (fun d => K d) (e.drop + v) =
      (((packed B N K * (B+1)^e.j) / B^(N-v) % B : ℕ) : ℚ) * e.scale := by
  rw [digit K cap (by omega)]
  exact scaled N e K hv

theorem below_drop {r N : ℕ} (e : Edge r) (K : ℕ → ℚ) {u : ℕ} (hu : u < e.drop) :
    pushK N e K u = 0 := by
  unfold pushK
  apply sum_eq_zero
  intro d _
  apply sum_eq_zero
  intro l hl
  have := mem_range.mp hl
  rw [if_neg (by omega)]

/-- A row with a common denominator uses the same integer multiplication. -/
theorem packed_div {r B N : ℕ} (e : Edge r) (K : ℕ → ℕ) (D : ℚ)
    (cap : packed 1 N K * 2^e.j < B) {v : ℕ} (hv : v ≤ N) :
    (v.factorial : ℚ) * pushK N e (fun d => K d / D) (e.drop + v) =
      (((packed B N K * (B+1)^e.j) / B^(N-v) % B : ℕ) : ℚ) * e.scale / D := by
  rw [← packed_push e K cap hv, mul_div_assoc]
  congr 1
  unfold pushK
  simp only [div_eq_mul_inv, sum_mul, ite_mul, zero_mul]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro l _
  split
  · ring
  · rfl

#print axioms packed_push
#print axioms packed_div
end Convolution
end WarmCore.Intake.Shadow
