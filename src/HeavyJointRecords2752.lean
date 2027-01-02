import HeavyJointSweep2752
import Uniform2752LargeSweepJoined

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

variable {S L : Type} [Fintype L]

/-- Allow a common external factor for the forced bits, guard shift
and initial-set probability. This also covers zero physical mass. -/
theorem joint_records (pre post : List (Root X)) (v : Root X)
    (E : X → X → Prop) (b P d : X → ℚ) (e : X → X → ℚ) (R : Finset X)
    (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x) (he : ∀ x y, 0 ≤ e x y)
    (price : ∀ x, finalBase post (fun y => finalBase pre b y + d y) x ≤ P x)
    (ordinary : ∀ w ∈ pre ++ post, ∀ J, acquire w.coeff P J ≤ w.H * ∏ x ∈ J, w.a x)
    (first : jointHeads v P d) (common : ∀ w ∈ pre ++ v :: post, w.edge = e)
    (F : Finset X → ℚ) (u : ℚ) (hu : 0 ≤ u)
    (zero : ∀ A, ¬ Disjoint A R → F A ≤ 0)
    (cover : ∀ A, Disjoint A R → F A ≤ 0 ∨
      ∃ q : RecordProcess S L X E b e R A, F A ≤ q.total * u) :
    integrate E (pre ++ v :: post).reverse F ≤
      (((pre ++ v :: post).map Root.H).prod * ∏ x ∈ R, P x) * u := by
  let vs := pre ++ v :: post
  have cmp : ∀ A, F A ≤ cappedDirect E b e R A * u := by
    intro A
    unfold cappedDirect
    split
    next dis =>
      rcases cover A dis with h | ⟨q,h⟩
      · exact h.trans (mul_nonneg (sum_nonneg fun f _ => charge_nonneg hb he _ _) hu)
      · exact h.trans (mul_le_mul_of_nonneg_right (q.bound hb he) hu)
    next dis => simpa only [zero_mul] using zero A dis
  have hflat : integrate E vs.reverse F ≤ flat E b e vs.reverse R * u := by
    simpa only [sum_singleton,flat] using
      integrate_le_sum E vs.reverse ({()} : Finset Unit) (fun _ => u)
        F (fun _ => cappedDirect E b e R) (by simpa only [sum_singleton] using cmp)
  have h := flat_le E b e vs.reverse hb (by simpa [vs] using common) R
  rw [List.reverse_reverse] at h
  exact hflat.trans (mul_le_mul_of_nonneg_right
    (h.trans (matching_joint pre post v b P d hb hd price ordinary first R)) hu)

#print axioms joint_records
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
