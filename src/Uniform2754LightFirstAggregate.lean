import Uniform2754T2Sources

/-! UNTESTED. Rational form of `FirstSource` and its weighted aggregate.  `first_row_rat` rewrites the integer source
as `(sum_d fast) / rowUnit <= L w / 2^144` in the rationals for every window of the domain; `first_aggregate_rat` sums
this against nonnegative rational weights over a finite window set.  This is the form in which the stage-7 charge
`x(7,i) = sum_w c_i(w) * L w / 2^(192+144)` of the exact records bounds the public first-payment price.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open scoped Classical
noncomputable section
namespace Sources

theorem first_row_rat {q : ℕ} {L : Window → ℕ} (src : FirstSource q L) (i : Fin 3) (w : Window)
    (hw : domain q w) :
    ((∑ d, fast 5 gridUnit i q d false true w : ℕ) : ℚ) / (rowUnit gridUnit q : ℕ) ≤
      (L w : ℚ) / 2^144 := by
  have hpos : (0 : ℚ) < (rowUnit gridUnit q : ℕ) := by
    unfold rowUnit gridUnit; positivity
  rw [div_le_div_iff₀ hpos (by positivity)]
  have h := src i w hw
  have h' : (((2:ℕ)^144 * ∑ d, fast 5 gridUnit i q d false true w : ℕ) : ℚ) ≤
      ((L w * rowUnit gridUnit q : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at h'
  linarith

theorem first_aggregate_rat {q : ℕ} {L : Window → ℕ} (src : FirstSource q L) (i : Fin 3)
    (S : Finset Window) (hS : ∀ w ∈ S, domain q w) (c : Window → ℚ) (hc : ∀ w ∈ S, 0 ≤ c w) :
    ∑ w ∈ S, c w * (((∑ d, fast 5 gridUnit i q d false true w : ℕ) : ℚ) / (rowUnit gridUnit q : ℕ)) ≤
      ∑ w ∈ S, c w * ((L w : ℚ) / 2^144) :=
  sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (first_row_rat src i w (hS w hw)) (hc w hw)

#print axioms first_row_rat
#print axioms first_aggregate_rat
end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
