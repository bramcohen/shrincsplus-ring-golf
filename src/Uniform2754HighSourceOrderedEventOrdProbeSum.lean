import Uniform2754HighSourceOrderedEventOrdProbeApply

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (a : ℕ) (p : Phase) (S : Res)

theorem shift_pay (f g : ℕ → ℚ) (n : ℕ) :
    (∑ j ∈ range (n+1), (if j = 0 then 0 else f (j-1)) * g j) =
      ∑ j ∈ range n, f j * g (1+j) := by
  rw [sum_range_succ']
  simp only [ite_true,zero_mul,add_zero,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  apply sum_congr rfl
  intro j _
  rw [Nat.add_comm 1 j]

/-- No polynomial uniqueness argument is needed. This identity acts
directly on any continuation, including one clipped at count 16. -/
theorem mask_sum (xs : List Helper) (F : ℕ → ℚ) :
    refFold k a p xs (payoff S F) =
      ∑ n ∈ range (xs.length+1), counts k a p S xs n * F n := by
  induction xs generalizing F with
  | nil => simp [refFold,payoff,through,collected,allow_false,companions,counts]
  | cons i xs ih =>
    rw [fold_terms,ih,ih,List.length_cons]
    simp only [counts,add_mul,mul_assoc,sum_add_distrib,←mul_sum]
    rw [shift_pay,sum_range_succ (n := xs.length + 1) (f := fun n => counts k a p S xs n * F n),
      counts_vanish k a p S xs _ (Nat.lt_succ_self _)]
    ring

theorem probe_sum (xs : List Helper) (z : ℚ) :
    refFold k a p xs (jointProbe S z) =
      ∑ n ∈ range (xs.length+1), counts k a p S xs n * z^n := by
  rw [probe_product,counts_sum]

#print axioms mask_sum
#print axioms probe_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
