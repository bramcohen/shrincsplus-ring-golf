import Uniform2754HighSourceOrderedEventOrdXiFour
import Uniform2754HighSourceOrderedEventOrdFlagUpperFour
/-!
Form (b) for the touch rows, flag step.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Imports OrdXiFour (`xiW_four`) and OrdFlagUpperFour (`flagged_upper_four`), both integrated.
`xiW_sum_upper_four` : for a finite family `T` of site sets, a nonnegative-free weight `w`, `1 <= Xi` and a window `{c1,c2,c3,c4}`:
if the no-window-site-occupied sum is at most `B0` and the four first-occupied sums are at most `B1 .. B4`, then
`sum_{S in T} xiW Xi S {c1,c2,c3,c4} * w S <= B0 + Xi * (B1 + B2 + B3 + B4)`.
`xiW_sum_upper_four_sub` : the same split as `B0 + (Xi - 1) * (B1 + .. + B4) + (B1 + .. + B4)`, i.e. the plain sum `B0 + B1 + .. + B4` plus the
credit `(Xi - 1)` on the first-occupied terms (the form `Z_noocc + (Xi - 1) * sum of the four first-occupied terms` after adding the plain sum).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem xiW_sum_upper_four (T : Finset (Finset Site)) (Xi : ℝ) (hXi : 1 ≤ Xi) (c1 c2 c3 c4 : ZMod 2049)
    (w : Finset Site → ℝ) (B0 B1 B2 B3 B4 : ℝ)
    (h0 : ∑ S ∈ T with (¬ (∃ x ∈ S, cc x = c1) ∧ ¬ (∃ x ∈ S, cc x = c2) ∧ ¬ (∃ x ∈ S, cc x = c3) ∧ ¬ (∃ x ∈ S, cc x = c4)), w S ≤ B0)
    (h1 : ∑ S ∈ T with (∃ x ∈ S, cc x = c1), w S ≤ B1)
    (h2 : ∑ S ∈ T with (¬ (∃ x ∈ S, cc x = c1) ∧ (∃ x ∈ S, cc x = c2)), w S ≤ B2)
    (h3 : ∑ S ∈ T with (¬ (∃ x ∈ S, cc x = c1) ∧ ¬ (∃ x ∈ S, cc x = c2) ∧ (∃ x ∈ S, cc x = c3)), w S ≤ B3)
    (h4 : ∑ S ∈ T with (¬ (∃ x ∈ S, cc x = c1) ∧ ¬ (∃ x ∈ S, cc x = c2) ∧ ¬ (∃ x ∈ S, cc x = c3) ∧ (∃ x ∈ S, cc x = c4)), w S ≤ B4) :
    ∑ S ∈ T, xiW Xi S {c1, c2, c3, c4} * w S ≤ B0 + Xi * (B1 + B2 + B3 + B4) := by
  have key := flagged_upper_four T (fun S => ∃ x ∈ S, cc x = c1) (fun S => ∃ x ∈ S, cc x = c2)
    (fun S => ∃ x ∈ S, cc x = c3) (fun S => ∃ x ∈ S, cc x = c4) Xi hXi w B0 B1 B2 B3 B4 (by convert h0) (by convert h1) (by convert h2) (by convert h3) (by convert h4)
  calc ∑ S ∈ T, xiW Xi S {c1, c2, c3, c4} * w S
      = ∑ S ∈ T, (if (¬ (∃ x ∈ S, cc x = c1) ∧ ¬ (∃ x ∈ S, cc x = c2) ∧ ¬ (∃ x ∈ S, cc x = c3) ∧ ¬ (∃ x ∈ S, cc x = c4))
          then (1 : ℝ) else Xi) * w S := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [xiW_four]
    _ ≤ B0 + Xi * (B1 + B2 + B3 + B4) := by convert key using 3

theorem xiW_sum_upper_four_sub (T : Finset (Finset Site)) (Xi : ℝ) (hXi : 1 ≤ Xi) (c1 c2 c3 c4 : ZMod 2049)
    (w : Finset Site → ℝ) (B0 B1 B2 B3 B4 : ℝ)
    (h0 : ∑ S ∈ T with (¬ (∃ x ∈ S, cc x = c1) ∧ ¬ (∃ x ∈ S, cc x = c2) ∧ ¬ (∃ x ∈ S, cc x = c3) ∧ ¬ (∃ x ∈ S, cc x = c4)), w S ≤ B0)
    (h1 : ∑ S ∈ T with (∃ x ∈ S, cc x = c1), w S ≤ B1)
    (h2 : ∑ S ∈ T with (¬ (∃ x ∈ S, cc x = c1) ∧ (∃ x ∈ S, cc x = c2)), w S ≤ B2)
    (h3 : ∑ S ∈ T with (¬ (∃ x ∈ S, cc x = c1) ∧ ¬ (∃ x ∈ S, cc x = c2) ∧ (∃ x ∈ S, cc x = c3)), w S ≤ B3)
    (h4 : ∑ S ∈ T with (¬ (∃ x ∈ S, cc x = c1) ∧ ¬ (∃ x ∈ S, cc x = c2) ∧ ¬ (∃ x ∈ S, cc x = c3) ∧ (∃ x ∈ S, cc x = c4)), w S ≤ B4) :
    ∑ S ∈ T, xiW Xi S {c1, c2, c3, c4} * w S ≤ (B0 + (B1 + B2 + B3 + B4)) + (Xi - 1) * (B1 + B2 + B3 + B4) := by
  have h := xiW_sum_upper_four T Xi hXi c1 c2 c3 c4 w B0 B1 B2 B3 B4 h0 h1 h2 h3 h4
  linarith

#print axioms xiW_sum_upper_four
#print axioms xiW_sum_upper_four_sub

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
