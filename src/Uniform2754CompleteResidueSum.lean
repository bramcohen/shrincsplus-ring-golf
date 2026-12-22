import Uniform2754CompleteShiftTest
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

namespace Coins.Density
open Coins.Account Paired Wide.Repair.Hybrid
open PhysicalRanks
variable {n s B : ℕ} {c : Fin n → Account} {g : Fin n → List Act}
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected

/-- Compare a target cylinder of fixed tail against all 2049 displacements.
No representative is needed for a displacement with empty fiber. -/
theorem residueSum (hs : s ≤ 36) (hB : B ≤ s) (prog : ∀ i, program s (c i) (g i))
    (T K A M : Finset (Fin n)) (sub : T ⊆ A)
    (idle : ∀ i, i ∉ A → ∀ a ∈ g i, a = .idle)
    (v : DrawRanks n) (u : Bonus n) (t : Tape) (U : Finset Tape)
    (tail : ∀ r ∈ U, ∀ i : Fin (46-s), r ⟨i.val,by omega⟩ = t ⟨i.val,by omega⟩)
    (q : ℕ) (copies : ∀ y, (U.filter fun r => displacement s B r t = y).card ≤ q)
    (S : Fin n → Finset Seed) (level : Fin n → ℕ) (d : Fin n → ℚ) (dn : ∀ i, 0 ≤ d i)
    (mean : ∀ i ∈ A, meanBound s (S i) (d i))
    (peak : ∀ i ∈ A, bounded s (S i) (d i * surcharge M level i)) :
    (∑ r ∈ U, ∑ x ∈ Fintype.piFinset S, test s B g T K v r u x) ≤
      (q : ℚ) * (2049 * ((∏ i ∈ A, d i) * markedFactor M A level) *
        ∑ z ∈ Fintype.piFinset (expand S A), test s B g T K v t u z) := by
  let G := test s B g T K v t u
  let F := fun y (x : Fin n → Seed) => G (rebase s y ∘ x)
  have nn : ∀ z, 0 ≤ G z := by
    intro z
    unfold G test Masks.ind
    split_ifs <;> norm_num
  have bound := markedEnlarge (by omega : s ≤ 46) S A M level d dn mean peak F G nn
    (shiftedTest hs hB prog T K A sub idle v u t)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))
  rw [← sum_fiberwise_of_maps_to (fun r (_ : r ∈ U) => mem_univ (displacement s B r t)),mul_sum]
  refine sum_le_sum fun y _ => ?_
  let V := U.filter fun r => displacement s B r t = y
  refine le_trans (b := ∑ _r ∈ V, ∑ x ∈ Fintype.piFinset S, F y x) ?_ ?_
  · apply le_of_eq
    refine sum_congr rfl fun r hr => sum_congr rfl fun x _ => ?_
    obtain ⟨mem,eq⟩ := mem_filter.mp hr
    rw [rebaseTest hs hB prog T K A sub idle v u r t x (tail r mem),eq]
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (copies y)) (sum_nonneg fun x _ => nn _)

#print axioms residueSum
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
