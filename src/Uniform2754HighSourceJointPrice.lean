import Uniform2754HighSourceJointAssignments
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch Finset
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 14000
variable {s : Shape} {f : FrameOf} {k : Fin 3} {t : ℕ} (P : Prefix s f k t)
    (U : Fin 3 → Plan t) (T : (Fin 3 → Option Trace) → Prop)
    {lag i j l : ℕ}

def normalized (i j l : ℕ) := (scale i j l:ℚ) * sumSeats P U T / 6

theorem priceRoles (h : keeps P)
    (a : suitable P lag i j l 0 (U 0).stop) (b : suitable P lag i j l 1 (U 1).stop)
    (c : suitable P lag i j l 2 (U 2).stop) :
    normalized P U T i j l ≤
    prior P * charge s lag i j l / (6*2048^3) * continuationFee U T := by
  unfold normalized
  rw [assigned P U T h,←mul_assoc,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (fixedRoles P a b c) (probNN _)

theorem sumPrices {α : Type} (F : Finset α) (w : α → ℚ)
    (L : α → Fin 3 → Plan t) (A : α → (Fin 3 → Option Trace) → Prop)
    (h : keeps P) (m : ∀ x ∈ F, 0 ≤ w x)
    (p : ∀ x ∈ F, ∀ u : Fin 3, suitable P lag i j l u.val (L x u).stop) :
    (∑ x ∈ F, w x * normalized P (L x) (A x) i j l) ≤
    prior P * charge s lag i j l / (6*2048^3) *
      (∑ x ∈ F, w x * continuationFee (L x) (A x)) := by
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [mul_left_comm _ (w x)]
  exact mul_le_mul_of_nonneg_left (priceRoles P (L x) (A x) h
    (p x hx 0) (p x hx 1) (p x hx 2)) (m x hx)
#print axioms priceRoles
#print axioms sumPrices
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
