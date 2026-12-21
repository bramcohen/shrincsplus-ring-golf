import Uniform2754OrderedDateTwelveRows
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-!
UNTESTED (not built by the author).

Piece (41): the date-twelve rows as pure natural-number inequalities.

For a natural-number sheet `S` scaled by `M` (the archive's `cash S = S / 2^128`, so `M = 2^128`), the term
`dateTwelveTerm (S / M) N k h` equals one fraction with natural numerator
`S k h * (N)_(k+h) * 2048^(N-(k+h)) * (N! / h!)` over `M * k! * 2048^N * N!`.  Hence a row inequality is a single
comparison of natural numbers, the shape `decide +kernel` evaluates without rationals:

* `dateTwelveTerm_nat`: the fraction identity for `k + h <= N`;
* `dateTwelveRow_of_nat`: if `(sum_h numerator_h) * Rd <= Rn * (M * k! * 2048^N * N!)` then the row sum over
  `h < N + 1 - k` is at most `Rn / Rd`.

Everything is for a variable population `N` (specialize to 77 at the end, never reduce `77` inside a proof).

* `dateTwelveBound_of_nat_rows`: the assembly at population 77 with one common denominator `D`: if for every
  `k <= 77` the natural-number row comparison `(sum_j numerator_j) * D <= Rn k * (M * k! * 2048^77 * 77!)`
  holds and `(sum_{k < 78} Rn k) * 2^25 <= D`, then `DateTwelveBound` of the sheet `S / M`.

Consumer: the 78 row bounds of `OrderedDateTwelveRows.dateTwelveBound_of_rows` for `cash canonical36`.

No `sorry`.
-/
namespace Uniform2754.OrderedAssign
open Finset

theorem dateTwelveTerm_nat (S : ℕ → ℕ → ℕ) (M : ℕ) (hM : 0 < M) (N k h : ℕ) (hkh : k + h ≤ N) :
    dateTwelveTerm (fun a b => (S a b : ℚ) / (M : ℚ)) N k h =
      ((S k h * N.descFactorial (k + h) * 2048 ^ (N - (k + h)) * (N.factorial / h.factorial) : ℕ) : ℚ) /
        ((M : ℚ) * (k.factorial : ℚ) * 2048 ^ N * (N.factorial : ℚ)) := by
  have hdvd : h.factorial ∣ N.factorial := Nat.factorial_dvd_factorial (by omega)
  have hd : (N.factorial : ℚ) = ((N.factorial / h.factorial : ℕ) : ℚ) * (h.factorial : ℚ) := by
    have := Nat.div_mul_cancel hdvd
    exact_mod_cast this.symm
  have hp : (2048 : ℚ) ^ N = 2048 ^ (N - (k + h)) * 2048 ^ (k + h) := by
    rw [← pow_add]
    congr 1
    omega
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hh : (h.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos h).ne'
  have hk : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hq : ((N.factorial / h.factorial : ℕ) : ℚ) ≠ 0 := by
    have : 0 < N.factorial / h.factorial := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos N) hdvd)
      (Nat.factorial_pos h)
    exact_mod_cast this.ne'
  have h2 : (2048 : ℚ) ^ (N - (k + h)) ≠ 0 := by positivity
  have h3 : (2048 : ℚ) ^ (k + h) ≠ 0 := by positivity
  unfold dateTwelveTerm tariffT
  rw [hd, hp]
  push_cast
  first
    | (field_simp; ring)
    | field_simp

theorem dateTwelve_sum_div (f : ℕ → ℚ) (c : ℚ) (s : Finset ℕ) :
    (∑ j ∈ s, f j) / c = ∑ j ∈ s, f j / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem dateTwelveRow_of_nat (S : ℕ → ℕ → ℕ) (M : ℕ) (hM : 0 < M) (N k : ℕ) (Rn Rd : ℕ) (hRd : 0 < Rd)
    (h : (∑ j ∈ range (N + 1 - k),
        S k j * N.descFactorial (k + j) * 2048 ^ (N - (k + j)) * (N.factorial / j.factorial)) * Rd ≤
      Rn * (M * k.factorial * 2048 ^ N * N.factorial)) :
    ∑ j ∈ range (N + 1 - k), dateTwelveTerm (fun a b => (S a b : ℚ) / (M : ℚ)) N k j ≤
      (Rn : ℚ) / (Rd : ℚ) := by
  have e : ∑ j ∈ range (N + 1 - k), dateTwelveTerm (fun a b => (S a b : ℚ) / (M : ℚ)) N k j =
      ((∑ j ∈ range (N + 1 - k),
        S k j * N.descFactorial (k + j) * 2048 ^ (N - (k + j)) * (N.factorial / j.factorial) : ℕ) : ℚ) /
        ((M : ℚ) * (k.factorial : ℚ) * 2048 ^ N * (N.factorial : ℚ)) := by
    rw [Nat.cast_sum, dateTwelve_sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    exact dateTwelveTerm_nat S M hM N k j (by omega)
  rw [e]
  have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have hkq : (0 : ℚ) < (k.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos k
  have hNq : (0 : ℚ) < (N.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos N
  have hpq : (0 : ℚ) < (2048 : ℚ) ^ N := pow_pos (by norm_num) N
  have hpos : (0 : ℚ) < (M : ℚ) * (k.factorial : ℚ) * 2048 ^ N * (N.factorial : ℚ) :=
    mul_pos (mul_pos (mul_pos hMq hkq) hpq) hNq
  have hRq : (0 : ℚ) < (Rd : ℚ) := by exact_mod_cast hRd
  rw [div_le_div_iff₀ hpos hRq]
  exact_mod_cast h

theorem dateTwelveBound_of_nat_rows (S : ℕ → ℕ → ℕ) (M : ℕ) (hM : 0 < M) (Rn : ℕ → ℕ) (D : ℕ)
    (hD : 0 < D)
    (rows : ∀ k, k ≤ 77 → (∑ j ∈ range (77 + 1 - k),
        S k j * (77 : ℕ).descFactorial (k + j) * 2048 ^ (77 - (k + j)) *
          ((77 : ℕ).factorial / j.factorial)) * D ≤
      Rn k * (M * k.factorial * 2048 ^ 77 * (77 : ℕ).factorial))
    (outer : (∑ k ∈ range 78, Rn k) * 2 ^ 25 ≤ D) :
    DateTwelveBound (fun a b => (S a b : ℚ) / (M : ℚ)) := by
  refine dateTwelveBound_of_rows (fun k => (Rn k : ℚ) / (D : ℚ)) ?_ ?_
  · intro k hk
    exact dateTwelveRow_of_nat S M hM 77 k (Rn k) D hD (rows k hk)
  · have hDq : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
    have h25 : (0 : ℚ) < 2 ^ 25 := by norm_num
    show ∑ k ∈ range 78, (Rn k : ℚ) / (D : ℚ) ≤ 1 / 2 ^ 25
    rw [← dateTwelve_sum_div (fun k => (Rn k : ℚ)) (D : ℚ) (range 78), ← Nat.cast_sum,
      div_le_div_iff₀ hDq h25, one_mul]
    exact_mod_cast outer

#print axioms dateTwelveTerm_nat
#print axioms dateTwelveBound_of_nat_rows
#print axioms dateTwelveRow_of_nat

end Uniform2754.OrderedAssign
