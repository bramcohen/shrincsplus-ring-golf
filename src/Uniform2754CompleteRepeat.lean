import Uniform2754CompleteProjection
import Uniform2754HighEndpointClassEightReview
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000

open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
variable {n j : ℕ} {k : Fin 3} {I : Type}

/-- Adapt the three return counts from classReviewPrice to the actual
residual witness. Each return is charged at its own marker weight. -/
theorem residualReview (hj : Ordinary2754.interior j) (bucket : Fin 8) (hn : n ≤ 28)
    (s : Ticket → Finset I) (v : ∀ x, I → Population k n j x)
    (cover : ∀ x b, prior k j x b → ∃ a ∈ s x, history (v x a).H b)
    (M : ℕ → ℚ)
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).mass d) ≤ M d) :
    occurrenceCost (Sizes.group j bucket) k n ≤ classReview bucket.succ n j M := by
  let cl := bucket.succ
  have last : j + 11 ≤ 46 := by have := hj.2; omega
  have wide : n ≤ 77 := by omega
  let coef := fun (c m : ℕ) => (genC c (m-c) : ℚ) * markD c (m-c) / 1024^c
  have coefNN : ∀ c m, 0 ≤ coef c m := fun c m => coefNN c (m-c)
  let F := fun (x : Ticket) (m : ℕ) => ∑ c ∈ range 3, coef c m * ∑ a ∈ s x, (v x a).mass (m-c)
  have pay : ∀ x m, m ∈ sizes n 11 cl →
      probability (bySize k x j 11 m (prior (n:=n) k j x)) ≤ F x m := by
    intro x m hm
    have sf := sizesFacts cl hm
    refine (bucketUnion _ (s x) (fun a => bySize k x j 11 m (history (v x a).H))
      (fun a => ∑ c ∈ range 3, coef c m * (v x a).mass (m-c)) ?_
      (fun a _ => (v x a).sizeReview last wide m (by omega) (by omega))).trans (le_of_eq ?_)
    · rintro b ⟨pb, xs, e, l⟩
      obtain ⟨a, ha, hb⟩ := cover x b pb
      exact ⟨a, ha, hb, xs, e, l⟩
    · rw [sum_comm]
      exact sum_congr rfl (fun c _ => (mul_sum ..).symm)
  refine (residualLeaf hj bucket F pay).trans ?_
  unfold classReview
  rw [← mul_assoc, meanSum, mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by unfold leafFactor; positivity)
  apply sum_le_sum
  intro m _
  show Load.unitCap k * avg (fun x => ∑ c ∈ range 3, coef c m * ∑ a ∈ s x, (v x a).mass (m-c)) ≤ _
  rw [meanSum, mul_sum]
  apply sum_le_sum
  intro c _
  rw [avgTimes, mul_left_comm]
  split_ifs with hd
  · exact mul_le_mul_of_nonneg_left (upper _ hd) (coefNN c m)
  · have z : ∀ x, ∑ a ∈ s x, (v x a).mass (m-c) = 0 := by
      intro x
      apply sum_eq_zero
      intro a _
      unfold Population.mass
      rw [ocZero _ (show n < m-c by omega), mul_zero]
    simp [z, avg]

#print axioms residualReview
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
