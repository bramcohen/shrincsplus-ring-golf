import Uniform2754BlockLiftAggregate

namespace Alias29.U2754.BlockLift
open Finset
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 3500
open scoped Classical

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.BlockCut
open Short2755.Primary.RootGame.Alias29.Paths
open _root_.Uniform2754.Block (Rank)
open Polynomial (C)
set_option exponentiation.threshold 3000
set_option linter.unusedSectionVars false

variable {R J T : Type} [CommSemiring R] [Fintype J] [DecidableEq J]
    (k : ℕ) (A : Finset (Fin 4)) (z : R) (t : Finset T)
    (aim : T → Rank) (new : T → J → Run) (newTag : T → J → Ranks) (u : T → R)


open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Short2755.Primary.RootGame.Alias29.Contacts.Masks (ind)

def tableRow : R :=
  if ne : A.Nonempty then
    lift 8 k (Fintype.card J) (earlyCount (A.min' ne) : R)
      (lowRow A z t aim new newTag u (A.min' ne))
  else
    (∑ v : Middle, z ^ ((Run.initial (middleEnd v)).atom 2).stay) ^ k *
      ∑ y ∈ t, u y * z ^ survivors (new y)

theorem table_ok (h : ∀ y ∈ t, ∀ j, activation (new y j)) :
    tableRow k A z t aim new newTag u = fullRow k A z t aim new newTag u := by
  unfold tableRow
  split
  · rename_i ne
    exact (aggregate _ _ _ _ _ _ _ _ ne h).symm
  · rename_i e
    rw [not_nonempty_iff_eq_empty.mp e,fullRow,mul_sum]
    apply sum_congr rfl
    intro y _
    rw [unconditioned]
    simp only [Fintype.card_fin,one_mul]

variable (fee : T → ℚ) (s : ℕ) (M : WordMask)
def entry : ℚ :=
  difference (fun B => (tableRow k B (Polynomial.X : Polynomial ℚ) t aim new newTag
    (fun y => C (fee y))).coeff s) M

theorem table_exact (h : ∀ y ∈ t, ∀ j, activation (new y j)) :
    entry k t aim new newTag fee s M =
      ∑ y ∈ t, ∑ x : Fin k → Middle,
        fee y * ind (survivors (runs middleEnd x (new y)) = s) *
        ind (unearned middleEnd middleTags x (new y) (newTag y) (vec 2 (aim y)) = M) := by
  have split (B : WordMask) : tableRow k B (Polynomial.X : Polynomial ℚ) t aim new newTag
      (fun y => C (fee y)) = ∑ y ∈ t, ∑ x : Fin k → Middle,
        polyRow middleEnd middleTags x (new y) (newTag y) (vec 2 (aim y)) B
          (fun _ => 1) (fee y) := by
    rw [table_ok _ _ _ _ _ _ _ _ h]
    simp only [fullRow,polyRow,map_one]
  unfold entry difference
  simp_rw [split]
  simp only [Polynomial.finsetSum_coeff,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have e := exact_mask middleEnd middleTags (new y) (newTag y) (vec 2 (aim y))
    (fun _ => 1) (fee y) s (Fin k) M
  simpa only [difference,Polynomial.finsetSum_coeff,mul_sum,survivorsAt,prod_const_one,
    one_mul] using e

theorem entry_nonneg (h : ∀ y ∈ t, ∀ j, activation (new y j))
    (nn : ∀ y ∈ t, 0 ≤ fee y) : 0 ≤ entry k t aim new newTag fee s M := by
  rw [table_exact _ _ _ _ _ _ _ _ h]
  have pos (P : Prop) : 0 ≤ ind P := by unfold ind;split <;> simp
  exact sum_nonneg fun y my => sum_nonneg fun x _ =>
    mul_nonneg (mul_nonneg (nn y my) (pos _)) (pos _)
#print axioms table_exact
#print axioms entry_nonneg

end
end Alias29.U2754.BlockLift

