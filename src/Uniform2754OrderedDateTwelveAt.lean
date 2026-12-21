import Uniform2754OrderedDateTwelveCeil

namespace Uniform2754.OrderedAssign
open Finset

def DateTwelveBoundAt (c : ℚ) (t8 : ℕ → ℕ → ℚ) : Prop :=
  dateTwelveSum t8 77 ≤ c

theorem dateTwelveBoundAt_of_ceil {t8 : ℕ → ℕ → ℚ} (S : ℕ → ℕ → ℕ)
    (M : ℕ) (hM : 0 < M) (D : ℕ) (hD : 0 < D)
    (cap : ∀ k h, k + h ≤ 77 → t8 k h ≤ (S k h : ℚ) / M)
    (a b : ℕ) (hb : 0 < b)
    (outer : (∑ k ∈ range 78, rowCeil S M 77 D k) * b ≤ a * D) :
    DateTwelveBoundAt ((a:ℚ) / b) t8 := by
  refine (dateTwelveSum_mono_cap cap).trans ?_
  rw [dateTwelveSum_eq]
  refine (sum_le_sum (fun k _ => dateTwelveRow_of_nat S M hM 77 k
    (rowCeil S M 77 D k) D hD (rowNum_mul_le_ceil S hM 77 D k))).trans ?_
  rw [← dateTwelve_sum_div, ← Nat.cast_sum,
    div_le_div_iff₀ (Nat.cast_pos.mpr hD) (Nat.cast_pos.mpr hb)]
  exact_mod_cast outer

#print axioms dateTwelveBoundAt_of_ceil
end Uniform2754.OrderedAssign
