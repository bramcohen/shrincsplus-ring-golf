import Uniform2754TransitionPrice
namespace Uniform2754.Transition
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Paths
open BlockCut BlockCut.Correction Finset
open _root_.Alias29.U2754.BlockLift
open Short2755.Primary.RootGame.Alias29.Contacts.Masks (ind)
open _root_.Uniform2754.Block
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

def residual (f : Mask → ℚ) (c : Fin 4 → ℚ) (A : Mask) := f A - ∑ i ∈ A, c i

theorem adjust (f : Mask → ℚ) (c : Fin 4 → ℚ) (hc : increment f c)
    (A B : Mask) (h : suffix A B) (full : A = univ → B = univ) :
    residual f c A ≤ residual f c B := by
  have a := telescope f c hc A B h full
  have d := sum_sdiff h.1 (f := c)
  unfold residual
  linarith

variable {H : Type} [Fintype H] (r : H → Run) (tag : H → Fin 4 → ℕ) (target : Fin 4 → ℕ)

theorem runPrice (f : Mask → ℚ) (c : Fin 4 → ℚ) (hc : increment f c)
    (s : ∀ h, total target ≤ total (tag h)) (few : (fresh r).card < 8) :
    residual f c (misses univ (exactAt r tag target)) ≤
      residual f c (misses univ (cutAt r tag target)) := by
  apply adjust f c hc _ _ (cutSuffix ..)
  rw [allMiss,allMiss]
  exact (noFourth r tag target s few).mp

variable {J T : Type} [Fintype J] [DecidableEq J]
    (k : ℕ) (t : Finset T) (aim : T → Rank)
    (new : T → J → Run) (newTag : T → J → Ranks) (fee : T → ℚ) (s : ℕ)

theorem middlePrice (f : Mask → ℚ) (c : Fin 4 → ℚ) (hc : increment f c)
    (h : ∀ y ∈ t, ∀ j, activation (new y j)) (nn : ∀ y ∈ t, 0 ≤ fee y)
    (small : Fintype.card J < 8) (digits : ∀ y ∈ t, ∀ j, total (newTag y j) = 12) :
    ∑ M : Mask, originalEntry k t aim new newTag fee s M * residual f c M ≤
      ∑ M : Mask, entry k t aim new newTag fee s M * residual f c M := by
  simp_rw [originalEntry,table_exact _ _ _ _ _ _ _ _ h,sum_mul]
  rw [sum_comm,sum_comm (s := univ) (t := t)]
  apply sum_le_sum
  intro y hy
  rw [sum_comm,sum_comm (s := univ) (t := univ (α := Fin k → Middle))]
  apply sum_le_sum
  intro x _
  have pos (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> simp
  have e : residual f c (missed k aim new newTag x y) ≤
      residual f c (granted k aim new newTag x y) := by
    apply runPrice (runs middleEnd x (new y)) (ranks middleTags x (newTag y))
      (vec 2 (aim y)) f c hc
    · rintro (i|j)
      · change total (vec 2 (aim y)) ≤ total (vec 2 (x i).2)
        rw [fixed,fixed]
      · change total (vec 2 (aim y)) ≤ total (newTag y j)
        rw [fixed,digits y hy j]
    · rw [(counts middleEnd x (new y) (h y hy) 0).2]
      exact small
  have b := mul_le_mul_of_nonneg_left e (mul_nonneg (nn y hy)
    (pos (survivors (runs middleEnd x (new y)) = s)))
  simpa [ind,mul_ite,ite_mul,granted] using b

theorem separate (W : Mask → ℚ) (f : Mask → ℚ) (c : Fin 4 → ℚ) :
    ∑ M, W M * residual f c M =
      ∑ M, W M * f M - ∑ i, c i * ∑ M : Mask, if i ∈ M then W M else 0 := by
  simp_rw [residual,mul_sub,mul_sum,sum_sub_distrib]
  congr 1
  rw [sum_comm (s := (univ : Finset (Fin 4))) (t := (univ : Finset Mask))]
  apply sum_congr rfl
  intro M _
  simp [mul_ite,← sum_filter,mul_comm]

#print axioms runPrice
#print axioms middlePrice
#print axioms separate
end
end Uniform2754.Transition
