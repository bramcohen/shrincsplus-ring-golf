import Uniform2754HighSourceOrderedEventOrdProbeAffine

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (a : ℕ) (p : Phase) (S : Res)

def term (i : Helper) (b : Bool) : ℚ :=
  coeff k a i.pattern p S 4 i.companion b

/-- Append one possible companion to the count distribution. -/
def counts : List Helper → ℕ → ℚ
  | [], n => if n = 0 then 1 else 0
  | i :: xs, n =>
    term k a p S i false * counts xs n +
      term k a p S i true * (if n = 0 then 0 else counts xs (n-1))

theorem counts_vanish (xs : List Helper) (n : ℕ) (hn : xs.length < n) :
    counts k a p S xs n = 0 := by
  induction xs generalizing n with
  | nil => simp [counts,show n ≠ 0 by omega]
  | cons i xs ih =>
    rw [List.length_cons] at hn
    rw [counts,if_neg (by omega),ih n (by omega),ih (n-1) (by omega)]
    ring

theorem shift_sum (f : ℕ → ℚ) (z : ℚ) (n : ℕ) :
    (∑ j ∈ range (n+1), (if j = 0 then 0 else f (j-1)) * z^j) =
      z * ∑ j ∈ range n, f j * z^j := by
  rw [sum_range_succ',mul_sum]
  simp only [pow_zero,mul_one,ite_true,add_zero,Nat.succ_ne_zero,ite_false,
    Nat.add_sub_cancel,pow_succ]
  apply sum_congr rfl
  intro j _
  ring

theorem counts_sum (xs : List Helper) (z : ℚ) :
    (∑ n ∈ range (xs.length+1), counts k a p S xs n * z^n) =
      (xs.map (fun i => probeValue k a i.pattern p S z 4 i.companion)).prod := by
  induction xs with
  | nil => simp [counts]
  | cons i xs ih =>
    rw [List.length_cons,List.map_cons,List.prod_cons,coeff_eq]
    simp only [counts,add_mul,mul_assoc,sum_add_distrib,←mul_sum]
    rw [shift_sum,sum_range_succ (f := fun n => counts k a p S xs n * z^n),
      counts_vanish k a p S xs _ (Nat.lt_succ_self _),ih]
    unfold term
    ring

#print axioms counts_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
