import Uniform2754HighSourceOrderedEventOrdPinSingle
import Uniform2754HighSourceOrderedEventOrdPinDual

/-! At the pin date the continuation collapses to its own bond. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset ForestMass ForestJoint
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {R : ℕ → Finset Site} {b : ℕ → ℚ} {P : Finset Pin} {E : Field}
  {m t s N : ℕ} {x c u : Site}

theorem marked_nonneg (hb : ∀ a, 0 ≤ b a) : 0 ≤ marked b P t x := by
  unfold marked
  exact_mod_cast pow_nonneg (add_nonneg zero_le_one (hb t)) _

theorem arc_last (he : ∀ a y, 0 ≤ E a y) (hb : ∀ a, 0 ≤ b a) :
    (arc R b P E m s x c).coeff {(s+1,u)} ≤
      E s c * (if c = u then marked b P (s+1) u else 0) := by
  by_cases h : c = u
  · subst c
    rw [if_pos rfl]
    have hnn := mul_nonneg (he s u) (marked_nonneg (P := P) (t := s+1) (x := u) hb)
    change ForestJoint.leg R P E (label R b P E m) s x u {(s+1,u)} ≤ _
    cases m with
    | zero => simpa [ForestJoint.leg,label] using hnn
    | succ m =>
      simp only [ForestJoint.leg,singleton_ne_empty,↓reduceIte,label]
      split
      · exact hnn
      split
      · rwa [mul_zero]
      · rw [erase_singleton,← branch_coeff,branch_unit,mul_one]
        simp [bond,marked]
  · have ha : Avoids (s+1,u) (arc R b P E m s x c) := by
      apply avoids_arc
      · intro a y z h' hlt
        have := congrArg Prod.fst h'
        simp only at this
        omega
      · intro hh
        exact (h (congrArg Prod.snd hh)).elim
    rw [ha _ (mem_singleton_self _),if_neg h,mul_zero]

theorem first_truncate (hs : s < N) :
    (forestProduct R P E (labels R b P E N) N 0).coeff {(s+1,u)} =
    ∑ t ∈ range (s+1), ∑ x ∈ R t, value R b P E N (s+1,u) t x := by
  rw [forest_first]
  symm
  refine sum_subset (range_mono hs) fun t _ ht => ?_
  rw [mem_range] at ht
  exact sum_eq_zero fun _ _ => value_past (Nat.le_of_not_gt ht)

theorem first_le (hR : ∀ a, R a = ∅ ∨ ∃ y, R a = {y})
    (he : ∀ a y, 0 ≤ E a y) (hb : ∀ a, 0 ≤ b a) (hs : s < N) :
    (forestProduct R P E (labels R b P E N) N 0).coeff {(s+1,u)} ≤
      mass R E (s+1) u * marked b P (s+1) u := by
  let V := value R b P E N (s+1,u)
  have h := forward_bound hR he V s (fun _ ht _ => before_step he hb ht)
  rw [first_truncate hs,sum_range_succ]
  apply (add_le_add_left h _).trans
  let d := fun y : Site => if y = u then marked b P (s+1) u else 0
  have hl (x : Site) : V s x ≤ ∑ c ∈ kids {x}, E s c * d c := by
    unfold V
    rw [value,branch_first]
    exact sum_le_sum fun _ _ => arc_last he hb
  apply (dual_step hR he s (V s) d hl).trans
  simp [d,mul_ite]

#print axioms first_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
