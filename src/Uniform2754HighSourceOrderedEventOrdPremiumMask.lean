import Uniform2754HighSourceOrderedEventKernel

/-! A conditional comparison for joint covers. Charge the value of the empty
mask once, then compare only increments on nonempty masks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {D A : Type} [Fintype D] [DecidableEq D] [Fintype A]

def maskMass (p : D → ℚ) (S : Finset D) : ℚ :=
  (∏ d ∈ S, p d) * ∏ d ∈ univ \ S, (1 - p d)

theorem mask_total (p : D → ℚ) : ∑ S, maskMass p S = 1 := by
  have h := Finset.prod_add p (fun d => 1 - p d) univ
  have e : (univ : Finset D).powerset = univ := by ext; simp
  rw [e] at h
  simpa [maskMass] using h.symm

def jointMass (E : A → Prop) (M : A → Finset D) (S : Finset D) :=
  probability (fun b => E b ∧ M b = S)

theorem joint_total (E : A → Prop) (M : A → Finset D) :
    ∑ S, jointMass E M S = probability E := by
  simpa [jointMass] using prob_partition E M (fun _ => True)

theorem mask_compare (E : A → Prop) (M : A → Finset D) (p : D → ℚ)
    (V : Finset D → ℚ) (hv : ∀ S, V ∅ ≤ V S)
    (h : ∀ S : Finset D, S.Nonempty →
      jointMass E M S ≤ probability E * maskMass p S) :
    ∑ S, jointMass E M S * V S ≤ probability E * ∑ S, maskMass p S * V S := by
  have inc : ∑ S, jointMass E M S * (V S - V ∅) ≤
      ∑ S, (probability E * maskMass p S) * (V S - V ∅) := by
    apply sum_le_sum
    intro S _
    rcases S.eq_empty_or_nonempty with hS | hS
    · simp [hS]
    exact mul_le_mul_of_nonneg_right (h S hS) (sub_nonneg.mpr (hv S))
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, joint_total, ← mul_sum,
    mask_total, one_mul, mul_assoc] at inc
  linarith

#print axioms mask_compare
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
