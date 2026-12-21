import Uniform2754OrderedDateTwelveNat
/-!
UNTESTED (not built by the author).

Piece (44): the date-twelve scalar as ONE closed natural-number comparison, with no per-row numbers to choose.

`OrderedDateTwelveNat.dateTwelveBound_of_nat_rows` needs ceilings `Rn k` for 78 rows.  Take them from the same
evaluation: with `rowNum` the row numerator, `rowDen` its denominator and a precision `D`,

    rowCeil S M N D k = (rowNum S N k * D + rowDen M N k - 1) / rowDen M N k      (natural-number ceiling division)

satisfies `rowNum * D <= rowCeil * rowDen` by plain arithmetic (`rowNum_mul_le_ceil`, no evaluation).  So the 78 row
hypotheses are free, and only the outer comparison remains:

* `dateTwelveBound_of_ceil`: `(sum_{k < 78} rowCeil S M 77 D k) * 2^25 <= D` gives `DateTwelveBound (S / M)`.

The loss of the ceilings is at most `78 / D` in total; with `D = 2^40` against the forecast margin (`1.706e-8` vs
`2^-25 = 2.98e-8`) there is room.  The outer comparison is the single evaluation to price.

Consumer: `OrderedDateTwelveLedger.dateTwelveBound_table8_of_nat`, whose `rows` and `outer` this replaces.

No `sorry`.
-/
namespace Uniform2754.OrderedAssign
open Finset

/-- The numerator of the row-`k` bound at population `N`. -/
def rowNum (S : ℕ → ℕ → ℕ) (N k : ℕ) : ℕ :=
  ∑ j ∈ range (N + 1 - k),
    S k j * N.descFactorial (k + j) * 2048 ^ (N - (k + j)) * (N.factorial / j.factorial)

/-- The common denominator of the row-`k` bound. -/
def rowDen (M N k : ℕ) : ℕ := M * k.factorial * 2048 ^ N * N.factorial

/-- The natural-number ceiling of `rowNum * D / rowDen`. -/
def rowCeil (S : ℕ → ℕ → ℕ) (M N D k : ℕ) : ℕ :=
  (rowNum S N k * D + rowDen M N k - 1) / rowDen M N k

theorem rowDen_pos {M : ℕ} (hM : 0 < M) (N k : ℕ) : 0 < rowDen M N k :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM (Nat.factorial_pos k)) (pow_pos (by norm_num : 0 < 2048) N))
    (Nat.factorial_pos N)

theorem rowNum_mul_le_ceil (S : ℕ → ℕ → ℕ) {M : ℕ} (hM : 0 < M) (N D k : ℕ) :
    rowNum S N k * D ≤ rowCeil S M N D k * rowDen M N k := by
  have hb : 0 < rowDen M N k := rowDen_pos hM N k
  have h := Nat.lt_mul_div_succ (rowNum S N k * D + rowDen M N k - 1) hb
  unfold rowCeil
  generalize rowNum S N k * D = a at h ⊢
  generalize rowDen M N k = b at h hb ⊢
  generalize (a + b - 1) / b = q at h ⊢
  have e : q * b = b * q := Nat.mul_comm q b
  rw [e]
  have h2 : b * (q + 1) = b * q + b := by ring
  omega

theorem dateTwelveBound_of_ceil (S : ℕ → ℕ → ℕ) (M : ℕ) (hM : 0 < M) (D : ℕ) (hD : 0 < D)
    (outer : (∑ k ∈ range 78, rowCeil S M 77 D k) * 2 ^ 25 ≤ D) :
    DateTwelveBound (fun a b => (S a b : ℚ) / (M : ℚ)) :=
  dateTwelveBound_of_nat_rows S M hM (fun k => rowCeil S M 77 D k) D hD
    (fun k _ => rowNum_mul_le_ceil S hM 77 D k) outer

#print axioms rowNum_mul_le_ceil
#print axioms dateTwelveBound_of_ceil

end Uniform2754.OrderedAssign
