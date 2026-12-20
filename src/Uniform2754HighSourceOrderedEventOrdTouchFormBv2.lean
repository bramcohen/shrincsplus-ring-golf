import Uniform2754HighSourceOrderedEventOrdXiFour
import Uniform2754HighSourceOrderedEventOrdFlagUpperFour
/-!
Form (b) for the touch rows, flag step, variant 2 (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Same content as OrdTouchFormB, but with the four window predicates ABSTRACT (`p_k` with `p_k S <-> exists x in S, cc x = c_k`), so that the
hypotheses are stated with the same (classical) decidability instances as `flagged_upper_four` and no instance mismatch has to be unfolded.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem xiW_sum_upper_four_abs (T : Finset (Finset Site)) (Xi : ℝ) (hXi : 1 ≤ Xi) (c1 c2 c3 c4 : ZMod 2049)
    (w : Finset Site → ℝ) (B0 B1 B2 B3 B4 : ℝ) (p1 p2 p3 p4 : Finset Site → Prop)
    (hp1 : ∀ S, p1 S ↔ ∃ x ∈ S, cc x = c1) (hp2 : ∀ S, p2 S ↔ ∃ x ∈ S, cc x = c2)
    (hp3 : ∀ S, p3 S ↔ ∃ x ∈ S, cc x = c3) (hp4 : ∀ S, p4 S ↔ ∃ x ∈ S, cc x = c4)
    (h0 : ∑ S ∈ T with (¬ p1 S ∧ ¬ p2 S ∧ ¬ p3 S ∧ ¬ p4 S), w S ≤ B0)
    (h1 : ∑ S ∈ T with p1 S, w S ≤ B1)
    (h2 : ∑ S ∈ T with (¬ p1 S ∧ p2 S), w S ≤ B2)
    (h3 : ∑ S ∈ T with (¬ p1 S ∧ ¬ p2 S ∧ p3 S), w S ≤ B3)
    (h4 : ∑ S ∈ T with (¬ p1 S ∧ ¬ p2 S ∧ ¬ p3 S ∧ p4 S), w S ≤ B4) :
    ∑ S ∈ T, xiW Xi S {c1, c2, c3, c4} * w S ≤ B0 + Xi * (B1 + B2 + B3 + B4) := by
  have key := flagged_upper_four T p1 p2 p3 p4 Xi hXi w B0 B1 B2 B3 B4 h0 h1 h2 h3 h4
  have hcongr : ∀ S ∈ T, xiW Xi S {c1, c2, c3, c4} * w S =
      (if (¬ p1 S ∧ ¬ p2 S ∧ ¬ p3 S ∧ ¬ p4 S) then (1 : ℝ) else Xi) * w S := by
    intro S _
    rw [xiW_four]
    by_cases hh : (¬ p1 S ∧ ¬ p2 S ∧ ¬ p3 S ∧ ¬ p4 S)
    · have hh' : (¬ (∃ x ∈ S, cc x = c1) ∧ ¬ (∃ x ∈ S, cc x = c2) ∧ ¬ (∃ x ∈ S, cc x = c3) ∧ ¬ (∃ x ∈ S, cc x = c4)) := by
        simpa only [hp1 S, hp2 S, hp3 S, hp4 S] using hh
      rw [if_pos hh, if_pos hh']
    · have hh' : ¬ (¬ (∃ x ∈ S, cc x = c1) ∧ ¬ (∃ x ∈ S, cc x = c2) ∧ ¬ (∃ x ∈ S, cc x = c3) ∧ ¬ (∃ x ∈ S, cc x = c4)) := by
        simpa only [hp1 S, hp2 S, hp3 S, hp4 S] using hh
      rw [if_neg hh, if_neg hh']
  rw [Finset.sum_congr rfl hcongr]
  exact key

theorem xiW_sum_upper_four_abs_sub (T : Finset (Finset Site)) (Xi : ℝ) (hXi : 1 ≤ Xi) (c1 c2 c3 c4 : ZMod 2049)
    (w : Finset Site → ℝ) (B0 B1 B2 B3 B4 : ℝ) (p1 p2 p3 p4 : Finset Site → Prop)
    (hp1 : ∀ S, p1 S ↔ ∃ x ∈ S, cc x = c1) (hp2 : ∀ S, p2 S ↔ ∃ x ∈ S, cc x = c2)
    (hp3 : ∀ S, p3 S ↔ ∃ x ∈ S, cc x = c3) (hp4 : ∀ S, p4 S ↔ ∃ x ∈ S, cc x = c4)
    (h0 : ∑ S ∈ T with (¬ p1 S ∧ ¬ p2 S ∧ ¬ p3 S ∧ ¬ p4 S), w S ≤ B0)
    (h1 : ∑ S ∈ T with p1 S, w S ≤ B1)
    (h2 : ∑ S ∈ T with (¬ p1 S ∧ p2 S), w S ≤ B2)
    (h3 : ∑ S ∈ T with (¬ p1 S ∧ ¬ p2 S ∧ p3 S), w S ≤ B3)
    (h4 : ∑ S ∈ T with (¬ p1 S ∧ ¬ p2 S ∧ ¬ p3 S ∧ p4 S), w S ≤ B4) :
    ∑ S ∈ T, xiW Xi S {c1, c2, c3, c4} * w S ≤ (B0 + (B1 + B2 + B3 + B4)) + (Xi - 1) * (B1 + B2 + B3 + B4) := by
  have h := xiW_sum_upper_four_abs T Xi hXi c1 c2 c3 c4 w B0 B1 B2 B3 B4 p1 p2 p3 p4 hp1 hp2 hp3 hp4 h0 h1 h2 h3 h4
  linarith

#print axioms xiW_sum_upper_four_abs
#print axioms xiW_sum_upper_four_abs_sub

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
