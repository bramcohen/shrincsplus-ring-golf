import Uniform2754OrdinaryHistoryPoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

/-- Actual continuation or its alternate interval, before modular wrap. -/
def window (d y : ℕ) :=
  (2^d ≤ y ∧ y < 2^(d+1)) ∨ (1024+2^d ≤ y ∧ y ≤ 1024+2^(d+1))

theorem noFar {a d y : ℕ} (ha : a ≤ 1) (lo : 2 ≤ d) (hi : d ≤ 8) (w : window d y) :
    price 1024 (d-a) y = 0 := by
  unfold window at w
  unfold price
  apply if_neg
  rcases show a=0 ∨ a=1 by omega with rfl|rfl <;> interval_cases d <;> norm_num at w ⊢ <;> omega

theorem noMiddle {d y : ℕ} (lo : 2 ≤ d) (hi : d ≤ 9) (w : window d y) :
    price 1025 (d-1) y = 0 := by
  unfold window at w
  unfold price
  apply if_neg
  interval_cases d <;> norm_num at w ⊢ <;> omega

theorem noNear {c d y : ℕ} (hc : c ≤ 1) (lo : 2 ≤ d) (hi : d ≤ 9) (w : window d y) :
    price ((1024+2^c)*2+0) (d-c-1) y = 0 := by
  unfold window at w
  unfold price
  apply if_neg
  rcases show c=0 ∨ c=1 by omega with rfl|rfl <;> interval_cases d <;> norm_num at w ⊢ <;> omega

theorem calendar {a c d y : ℕ} (h : valid a c) (lo : 2 ≤ d) (hi : d ≤ 9) (w : window d y) :
    below (profile a c d 0 y) (if d=9 then (4*2^a,0,0) else (0,0,0)) := by
  unfold profile
  rw [noMiddle lo hi w,noNear h.2.1 lo hi w]
  split
  · rename_i e
    subst d
    rcases show a=0 ∨ a=1 by have := h.1; omega with rfl|rfl <;>
      unfold below price <;> split <;> norm_num
  rw [noFar h.1 lo (by omega) w]
  simp [below]

#print axioms calendar
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
