import Uniform2754HighSourceOrderedEventOrdIncreasingBlock

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- The least nondecreasing majorant of the front-entry continuation. -/
def running (tail : ℕ → ℚ) : ℕ → ℚ
  | 0 => tail 0
  | n+1 => max (running tail n) (tail (n+1))

theorem running_least (tail cap : ℕ → ℚ) (n : ℕ)
    (h : ∀ i ≤ n, tail i ≤ cap i) (hm : ∀ i < n, cap i ≤ cap (i+1)) :
    running tail n ≤ cap n := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [running]
    exact max_le ((ih (fun i hi => h i (by omega)) (fun i hi => hm i (by omega))).trans
      (hm n (by omega))) (h _ le_rfl)

theorem le_running (tail : ℕ → ℚ) (n : ℕ) : tail n ≤ running tail n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

theorem running_step (tail : ℕ → ℚ) (n : ℕ) : running tail n ≤ running tail (n+1) :=
  le_max_left _ _

theorem joint_running (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (n : ℕ)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i) :
    Increasing (jointPay paid fee (running tail) n) ∧
      ∀ m c, jointPay paid fee tail n m c ≤ jointPay paid fee (running tail) n m c := by
  constructor
  · exact joint_increasing paid fee _ n hf
      (fun i hi => (hn i hi).trans (le_running tail i)) (fun i _ => running_step tail i)
  intro m c
  apply mul_le_mul_of_nonneg_left (le_running tail _)
  apply prod_nonneg
  intro i _
  split
  · norm_num
  exact (hf i).1

#print axioms joint_running
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
