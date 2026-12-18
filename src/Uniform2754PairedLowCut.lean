import Uniform2754PairedLowSplit
import Uniform2754PairedLowJoinedEq
namespace Alias29.PairLite.Tape.P1
set_option maxHeartbeats 1000000
theorem cut {B : Rates} {C : Columns} {lo n : ℕ}
    (h : test B C lo n = true) (i : ℕ) (hi : lo ≤ i) (hu : i < lo+n) :
    test B C i 1 = true := by
  unfold test at *
  apply List.all_eq_true.mpr
  intro j hj
  have j0 : j=0 := Nat.lt_one_iff.mp (List.mem_range.mp hj)
  obtain rfl := j0
  have a := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hi,Nat.add_zero] using a

theorem pack {q D m : ℕ} {B : Rates} {C : Columns}
    (e : B = sparseRoll registered 16 q D m)
    (h : ∀ x : Fin 9, test (joinedStep 16 (10-m) q D B) C x.val 1 = true) :
    lookup C (sparseRoll registered 16 q D (m+1)) = sparseRoll registered 16 q D (m+1) := by
  have a := checkLookup h
  rw [joinedStepEq,e,sparseRollEq] at a
  rw [sparseRollEq,roll]
  exact a
#print axioms pack
end Alias29.PairLite.Tape.P1
