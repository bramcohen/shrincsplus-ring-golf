import Uniform2752LargeSweepSchedule
import Uniform2752LargeSweepTrace

set_option autoImplicit false
set_option maxRecDepth 12000
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

theorem fiber_sum {q : ℕ} {Y : Type} [Fintype Y] (f : Bucket q → Ticket → Y)
    (E : Bucket q → Ticket → Prop) :
    prob q E = ∑ y, prob q (fun a r => E a r ∧ f a r = y) := by
  rw [← prob_sum q univ (fun y a r => E a r ∧ f a r = y)]
  unfold prob
  refine congrArg avg (funext fun a => congrArg avg (funext fun r => ?_))
  rw [sum_eq_single_of_mem (f a r) (mem_univ _)]
  · simp
  · exact fun y _ ne => if_neg (fun h => ne h.2.symm)

abbrev History := Fin 30 × Trace (Fin 30) 11

def Schedule.price (s : Schedule) (k : Fin 3) (q e : ℕ) (h : History) : ℚ :=
  startMass k q h.1 * traceMass (preceding e) e (s.terminal e) (s.block e)
    (decide (e = 1)) h.1 h.2

theorem price_sum (s : Schedule) (k : Fin 3) (q e : ℕ) :
    ∑ h, s.price k q e h = s.cost k q e := by
  rw [Fintype.sum_prod_type]
  simp only [Schedule.price,← mul_sum,trace_sum,Schedule.cost,Schedule.blocks]

theorem cover_of_fibers {q : ℕ} (k : Fin 3) (s : Schedule) (e : ℕ)
    (f : Bucket q → Ticket → History) (E : Bucket q → Ticket → Prop)
    (cap : ∀ h, prob q (fun a r => E a r ∧ f a r = h) ≤ s.price k q e h) :
    prob q E ≤ s.cost k q e := by
  rw [fiber_sum f E,← price_sum]
  exact sum_le_sum fun h _ => cap h

#print axioms cover_of_fibers
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
