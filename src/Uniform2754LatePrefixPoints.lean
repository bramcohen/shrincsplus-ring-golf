import Uniform2754LatePrefixInitial
import Uniform2754LatePrefixRound

/-! Both the initial and the reactivation bounds fit the integer point
rates used in the transition fold. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Prefix

def rate (k : Fin 3) (t : ℕ) (g : GoalSite) (virgin : Bool) : ℚ :=
  (point (Event.width k) t g.distance virgin : ℚ) / unit

theorem first_le_rate (k : Fin 3) (t : ℕ) (g : GoalSite) (virgin : Bool) :
    firstRate k t g ≤ rate k t g virgin := by
  have pos : 0 < Event.width k - 1 := by fin_cases k <;> decide
  have scale : 0 < unit := by decide
  unfold rate point firstRate
  dsimp only
  refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _))
    (Nat.cast_nonneg _))
  split
  · exact_mod_cast fixed_bound _ unit (d:=(Event.width k-1)*2^t) (by positivity) scale
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem released_le_rate (k : Fin 3) {t : ℕ} (ht : 9 ≤ t) (g : GoalSite) :
    (g.mult : ℚ) / 2048 ≤ rate k t g false := by
  unfold rate point
  dsimp only
  refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _))
    (Nat.cast_nonneg _))
  have h : ¬ t < 9 := by omega
  simp only [h, decide_false, Bool.or_self, Bool.false_eq_true, if_false]
  cases g <;> decide +kernel

theorem firstActivation (k : Fin 3) (x : Ticket) {t : ℕ} (hi : t ≤ 44) (g : GoalSite)
    (s : Site) (far : distanceAtLeast ((Event.path k x).site t) s g.distance) (virgin : Bool) :
    probability (fun y => (Event.path k y).site t = s ∧ Event.owner k y ≠ Event.owner k x) ≤
      probability (fun y => Event.owner k y ≠ Event.owner k x) * rate k t g virgin :=
  (firstPoint k x hi g s far).trans
    (mul_le_mul_of_nonneg_left (first_le_rate k t g virgin) (probNN _))

theorem reactivation (k : Fin 3) {r t : ℕ} (lo : 1 ≤ r) (time : r ≤ t) (hi : t ≤ 44)
    (w : Path) {d : ℤ} (nz : d ≠ 0) (small : d.natAbs ≤ 4) (g : GoalSite)
    (s : Site) (far : distanceAtLeast (w.site t) s g.distance)
    (H : Ticket → Prop) (stable : stableUntil k r t H)
    (start : ∀ y, H y → shifted (w.site r) ((Event.path k y).site r) d) :
    probability (fun y => H y ∧ (Event.path k y).site t = s) ≤
      probability H * (priorFee d * rate k t g false) := by
  by_cases h : 9 ≤ t
  · refine (returnPoint k time hi w nz small g s far H stable start).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (released_le_rate k h g) (Nat.cast_nonneg _)) (probNN _)
  have zero : probability (fun y => H y ∧ (Event.path k y).site t = s) = 0 := by
    unfold probability avg
    rw [sum_eq_zero, zero_div]
    intro y _
    apply if_neg
    rintro ⟨hy, rfl⟩
    have gap := (returnFee nz small g (reaches time nz (start y hy) far)).1
    omega
  rw [zero]
  exact mul_nonneg (probNN _) (mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

#print axioms firstActivation
#print axioms reactivation
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
