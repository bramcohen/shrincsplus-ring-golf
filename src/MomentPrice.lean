import TrioCharge
import RootGamePool
namespace Short2755.Primary.RootGame.Moment
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open Grid.Join.CoverageSplit.RootInactive (both)
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

def cut (b x : ℚ) := min x (2*b)
def fee (b x : ℚ) := x - cut b x + (cut b x)^2/(4*b)
def factor (b : ℚ) := d .equal/b

theorem optimalAt {b x y : ℚ} (hb : 0 < b) (h : y ≤ x) :
    fee b x ≤ x-y+y^2/(4*b) := by
  unfold fee cut
  rcases le_total x (2*b) with lo|hi
  · rw [min_eq_left lo]
    have hp := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 4*b-x-y by linarith)
    field_simp
    nlinarith
  · rw [min_eq_right hi]
    field_simp
    nlinarith [sq_nonneg (2*b-y)]

theorem cheaper {b : ℚ} (hb : d .equal ≤ b) (x : ℚ) : fee b x ≤ price x := by
  have hd := (repricing .equal).1
  apply (optimalAt (hd.trans_le hb) (show clip x ≤ x from min_le_left _ _)).trans
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))

theorem nonneg {b : ℚ} (hb : 0 < b) (x : ℚ) : 0 ≤ fee b x :=
  add_nonneg (sub_nonneg.mpr (min_le_left _ _)) (by positivity)

variable {A J : Type} [Fintype A] [Fintype J]
theorem pathwise {b : ℚ} (hb : d .equal ≤ b) (x : ℚ) (f g : J → ℚ)
    (shrink : ∀ j, g j ≤ f j) (retained : ∑ j, f j ≤ x) :
    fee b x ≤ RootSize.diagonal f g + factor b * RootSize.interaction g + (x - ∑ j, f j) := by
  have hd := (repricing .equal).1
  have pos := hd.trans_le hb
  apply (optimalAt pos ((sum_le_sum fun j _ => shrink j).trans retained)).trans
  unfold RootSize.diagonal RootSize.interaction factor
  rw [sum_add_distrib,sum_sub_distrib,←sum_div]
  have e : (∑ j, (g j)^2)/(4*b) ≤ (∑ j, (g j)^2)/(4*d .equal) :=
    div_le_div_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _) (by positivity) (by linarith)
  have eq : d .equal / b * (((∑ j, g j)^2 - ∑ j, (g j)^2)/(4*d .equal)) =
      (∑ j, g j)^2/(4*b) - (∑ j, (g j)^2)/(4*b) := by field_simp
  rw [eq]
  linarith only [e]

theorem residualAt {b : ℚ} (hb : d .equal ≤ b) (x : A → ℚ) (f g : A → J → ℚ) {p c r : ℚ}
    (retained : ∀ a, ∑ j, f a j ≤ x a) (shrink : ∀ a j, g a j ≤ f a j)
    (diag : umean A (fun a => RootSize.diagonal (f a) (g a)) ≤ p)
    (cross : umean A (fun a => RootSize.interaction (g a)) ≤ c)
    (missing : umean A (fun a => x a - ∑ j, f a j) ≤ r) :
    umean A (fun a => fee b (x a)) ≤ p + factor b*c + r := by
  have hd := (repricing .equal).1
  have h := umean_mono fun a => pathwise hb (x a) (f a) (g a) (shrink a) (retained a)
  rw [umean_add,umean_add,umean_mul_left] at h
  exact h.trans (add_le_add (add_le_add diag
    (mul_le_mul_of_nonneg_left cross (div_nonneg hd.le (hd.le.trans hb)))) missing)
#print axioms residualAt
end
end Short2755.Primary.RootGame.Moment
