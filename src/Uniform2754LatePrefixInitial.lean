import Uniform2754LatePrefixReturn
import Uniform2754HighSourceScale

/-! First activation of a lane known to have a different owner. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000

variable (k : Fin 3)

def firstRate (t : ℕ) (g : GoalSite) : ℚ :=
  let u := Event.width k
  if g.distance < u*2^t then
    (((u*2^t+2048)/2049 - 2^t/2049 : ℕ) : ℚ) / (((u-1:ℕ) : ℚ) * 2^t)
  else 0

theorem ownerReach {x y : Ticket} {t D : ℕ} (off : Event.owner k y ≠ Event.owner k x)
    (far : distanceAtLeast ((Event.path k x).site t) ((Event.path k y).site t) D) :
    D < Event.width k * 2^t := by
  let d : ℤ := (Event.owner k y).val - (Event.owner k x).val
  have ne : (Event.owner k y).val ≠ (Event.owner k x).val := fun e => off (Fin.ext e)
  have nz : d ≠ 0 := by unfold d; omega
  have bound : d.natAbs + 1 ≤ Event.width k := by
    have := (Event.owner k y).isLt
    have := (Event.owner k x).isLt
    unfold d
    omega
  have start : shifted ((Event.path k x).site 0) ((Event.path k y).site 0) d := by
    change Geometry.same ((Event.owner k x).val + d) (Event.owner k y).val
    unfold Geometry.same d
    omega
  exact (reaches (Nat.zero_le t) nz start far).trans_le (Nat.mul_le_mul_right _ bound)

theorem firstPoint (x : Ticket) {t : ℕ} (hi : t ≤ 44) (g : GoalSite) (s : Site)
    (far : distanceAtLeast ((Event.path k x).site t) s g.distance) :
    probability (fun y => (Event.path k y).site t = s ∧ Event.owner k y ≠ Event.owner k x) ≤
      probability (fun y => Event.owner k y ≠ Event.owner k x) * firstRate k t g := by
  unfold firstRate
  dsimp only
  split
  · refine (offRatio k hi s (Event.owner k x)).trans (le_of_eq ?_)
    rw [offMean]
    have hp : 0 < Event.width k-1 := by fin_cases k <;> decide
    have hq := (Event.limits k).1
    field_simp
  · rename_i narrow
    rw [mul_zero]
    apply le_of_eq
    unfold probability avg
    rw [sum_eq_zero, zero_div]
    intro y _
    unfold Masks.ind
    apply if_neg
    rintro ⟨e,off⟩
    rw [←e] at far
    exact narrow (ownerReach k off far)

#print axioms firstPoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
