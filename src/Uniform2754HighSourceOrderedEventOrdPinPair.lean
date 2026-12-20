import Uniform2754HighSourceOrderedEventOrdPinArrival

/-! Price a single adjacent pair when its right endpoint has a root parent.
Canonical attachment removes every indirect term for that endpoint. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset ForestMass ForestJoint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {R : ℕ → Finset Site} {b : ℕ → ℚ} {P : Finset Pin} {E : Field}
  {s N : ℕ} {u : Site}

theorem first_direct (hR : ∀ a, R a = ∅ ∨ ∃ y, R a = {y})
    (he : ∀ a y, 0 ≤ E a y) (hb : ∀ a, 0 ≤ b a) (hs : s < N) (hu : u ∈ kids (R s)) :
    (forestProduct R P E (labels R b P E N) N 0).coeff {(s+1,u)} ≤
      E s u * marked b P (s+1) u := by
  rw [first_truncate hs,sum_eq_single s]
  · let d := fun y : Site => if y = u then marked b P (s+1) u else 0
    have hl (x : Site) : value R b P E N (s+1,u) s x ≤ ∑ c ∈ kids {x}, E s c * d c := by
      rw [value,branch_first]
      exact sum_le_sum fun _ _ => arc_last he hb
    apply (sum_le_sum (s := R s) (fun y _ => hl y)).trans
    rw [root_edges hR]
    simp [d,mul_ite,ForestMass.source,hu]
  · intro t _ ht
    refine sum_eq_zero fun x _ => ?_
    rw [value,branch_first]
    refine sum_eq_zero fun c _ => ?_
    have h0 : (t+1,c) = (s+1,u) → x ∉ R t := by simp [ht]
    exact avoids_root hu h0 _ (mem_singleton_self _)
  · simp

theorem first_nn (he : ∀ a y, 0 ≤ E a y) (hb : ∀ a, 0 ≤ b a) (p : Pin) :
    0 ≤ (forestProduct R P E (labels R b P E N) N 0).coeff {p} := by
  rw [forest_first]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => value_nonneg he hb p

theorem pair_le (hR : ∀ a, R a = ∅ ∨ ∃ y, R a = {y})
    (he : ∀ a y, 0 ≤ E a y) (hb : ∀ a, 0 ≤ b a) (hs : s < N)
    (hu : u ∉ kids (R s)) (hz : sh u ∈ kids (R s)) :
    ForestJoint.joint R b {(s+1,u),(s+1,sh u)} E N ≤
      (ForestMass.orph R E (s+1) u * ((1 + b (s+1) : ℚ) : ℝ)) * E s (sh u) := by
  have hu2 : sh (sh u) ≠ u := by
    intro h
    have heq := congrArg cc h
    rw [cc_sh,cc_sh,add_assoc] at heq
    have h2 : (1+1 : ZMod 2049) = 0 := add_left_cancel (heq.trans (add_zero _).symm)
    revert h2
    decide
  let A : Finset Pin := {(s+1,u),(s+1,sh u)}
  have ha := first_le (P := A) (u := u) hR he hb hs
  have hd := first_direct (P := A) hR he hb hs hz
  have hm : mass R E (s+1) u = ForestMass.orph R E (s+1) u := by
    simp [mass,ForestMass.orph,ForestMass.source,hu]
  rw [hm] at ha
  simp [marked,A,hu2,sh_ne_self] at ha hd
  rw [joint_pair (sh_ne_self u).symm hz hR N]
  push_cast
  exact mul_le_mul ha hd (first_nn he hb _) ((first_nn he hb _).trans ha)

#print axioms pair_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
