import Uniform2752LargeFirstReadPaidIncoming
import Uniform2752LargeSweepOrdinary

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Donor
namespace Board

def reaches (s : ℕ) (g : Bool) (v : Interval) :=
  s + (if g then 9 else 10) ≤ v.start ∧ v.start ≤ s+19

theorem root_window {w : Path} {s : ℕ} {i : ℕ × ℕ} {v : Interval} {g : Bool}
    (source : rooted w s i) (dest : Reads.target w v g)
    (live : (leg (atPoint i.1 i.2) v).delta ≠ 0) : reaches s g v := by
  obtain ⟨a,ha,date,pl⟩ := source.1
  have hi : v.start ≤ i.1 + 10 := ((leg _ _).support live).2.1
  refine ⟨?_,by omega⟩
  cases g
  · have lo : 10 ≤ v.start - s :=
      normal_min w s a (leg (atPoint i.1 i.2) v) pl date.symm dest live
    simp only [Bool.false_eq_true,if_false]
    omega
  · have lo : 9 ≤ v.start - s :=
      guard_placed_min w s a (leg (atPoint i.1 i.2) v) pl date.symm dest live
    simp only [if_true]
    omega

theorem window_zero {w : Path} {s : ℕ} {v : Interval} {g : Bool}
    (a : ℕ × ℕ → ℚ) (src : ∀ i, a i ≠ 0 → rooted w s i)
    (dest : Reads.target w v g) (outside : ¬ reaches s g v) (i : ℕ × ℕ) :
    increment a i v = 0 := by
  unfold increment
  by_cases none : a i = 0
  · rw [none,zero_mul]
  refine mul_eq_zero.mpr (Or.inr ?_)
  · by_contra live
    exact outside (root_window (src i none) dest live)

theorem early_of_reaches {s : ℕ} {v : Interval} {g : Bool}
    (active : reaches s g v) (stop : v.start ≤ 45) (guard : g = true → v.start = 44) :
    s ≤ 35 := by
  have low := active.1
  cases g <;> simp at low guard <;> omega

#print axioms window_zero
#print axioms early_of_reaches
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
