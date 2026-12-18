import Uniform2754HighSourceJointCharge
import Uniform2754HighSourceJointLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 12000

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t : ℕ} (P : Prefix s f k t)

def prior := P.fees.1*P.fees.2.1*P.fees.2.2

theorem positive : 0 ≤ prior P := by
  exact mul_nonneg (mul_nonneg (probNN _) (probNN _)) (probNN _)

theorem fixedRoles {lag i j l : ℕ} {x y z : Stop}
    (a : suitable P lag i j l 0 x) (b : suitable P lag i j l 1 y)
    (c : suitable P lag i j l 2 z) :
    (scale i j l : ℚ) * total (costs P x) (costs P y) (costs P z) / 6 ≤
    prior P * charge s lag i j l / (6 * 2048^3) := by
  obtain ⟨hx,ux,ex⟩ := singleBound P a
  obtain ⟨hy,uy,ey⟩ := singleBound P b
  obtain ⟨hz,uz,ez⟩ := singleBound P c
  have t := total_le hx hy hz ux uy uz
  rw [exactBill] at t
  have u : (scale i j l:ℚ) * perm (rates P x) (rates P y) (rates P z) ≤ charge s lag i j l := by
    exact_mod_cast bound ex ey ez
  calc
    _ ≤ (scale i j l:ℚ) * (prior P * perm (rates P x) (rates P y) (rates P z) / 2048^3) / 6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left t (by positivity)) (by norm_num)
    _ = prior P * ((scale i j l:ℚ) * perm (rates P x) (rates P y) (rates P z)) / (6*2048^3) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left u (positive P)) (by norm_num)
#print axioms fixedRoles
#print axioms checked
#print axioms repriced
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
