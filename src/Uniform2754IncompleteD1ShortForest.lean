import Uniform2754IncompletePrefixReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Forest

variable {g l y d : ℤ} {b : ℕ}

/-- The coarsest intervals end at a half step. Finer ones span at most half a step. -/
theorem advance {z : Spot} (hz : z ∈ moves g b d l y)
    (small : 16*d ≤ 5*size b) (k : ℤ) (start : y ≤ k*size b) :
    2*(arcs g b).right z ≤ 2*(k*size b) + size b ∨
    2*(arcs g b).right z ≤ 2*y + 2*d + size b := by
  have age := ((slotsMem _).mp (mem_filter.mp hz).1).1
  have left := (mem_filter.mp hz).2.2.2.1
  have a := (le_max_right _ _).trans (show Cover.L b z.1 z.2 ≤ y+d from left)
  have r : (arcs g b).right z ≤ (2*z.2+1)*size (b-z.1-1) := min_le_right _ _
  by_cases e : z.1 = 0
  · left
    rw [e,Nat.sub_zero] at a r
    have s : size b = 2 * size (b-1) := by
      rw [←size_succ, Nat.sub_add_cancel (by omega)]
    have p := size_pos (b-1)
    have x : z.2 ≤ k := by
      by_contra bad
      have h := mul_le_mul_of_nonneg_right (show 2*k+1 ≤ 2*z.2-1 by omega)
        (show 0 ≤ size (b-1) by omega)
      rw [s] at start small
      linarith
    have h := mul_le_mul_of_nonneg_right (show 2*z.2+1 ≤ 2*k+1 by omega)
      (show 0 ≤ size (b-1) by omega)
    rw [s]
    linarith
  right
  have le := size_mono (show b-z.1-1+1+1 ≤ b by omega)
  rw [size_succ,size_succ] at le
  linarith

theorem tooShort (w : Spot → ℚ) (small : 16*d ≤ 5*size b)
    (c : ℕ) (k : ℤ) (room : k+c ≤ g) (l y : ℤ) (need : Bool) (r : ℕ)
    (start : y ≤ k*size b)
    (one : c < 2 → 16*y + 3*size b ≤ 16*(k*size b))
    (two : c < 1 → 16*y + 6*size b ≤ 16*(k*size b)) :
    replay g b d w c l y need r = 0 := by
  have pos := size_pos b
  induction c generalizing l y need r k with
  | zero =>
    have bound := mul_le_mul_of_nonneg_right (show k ≤ g by simpa using room)
      (show 0 ≤ size b by omega)
    have := two (by decide)
    rw [replay,if_neg (by intro h; have := h.1; omega)]
  | succ c ih =>
    rw [replay]
    apply sum_eq_zero
    intro z hz
    have step := advance hz small k start
    have next (i : ℕ) : replay g b d w c (y+d) ((arcs g b).right z)
        (need && decide (z.1+1 ≠ b)) i = 0 := by
      apply ih (k+1) (by omega)
      · rw [add_mul,one_mul]; omega
      · intro; rw [add_mul,one_mul]; omega
      · intro h; have := one (by omega); rw [add_mul,one_mul]; omega
    cases r <;> simp only [liftMark,next,mul_zero,add_zero]

theorem shortRoot (w : Spot → ℚ) (small : 16*d ≤ 5*size b) {L c : ℕ}
    (lo : 2 ≤ c) (hi : c ≤ L) (r : ℕ) :
    replay L b d w c (-1) 0 true r = 0 :=
  tooShort w small c 0 (by omega) _ _ _ _ (by simp) (by omega) (by omega)

#print axioms shortRoot
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
