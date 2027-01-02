import Uniform2754PairedLowCacheEq
import Uniform2754PairedLowJoinedEq
namespace Alias29.PairLite.Tape.P1
set_option maxHeartbeats 1000000
section
/-- Check one x column at a time and combine without replaying its cells. -/
theorem join {B : Rates} {C : Columns} (h : ∀ x : Fin 9, test B C x.val 1 = true) :
    test B C 0 9 = true := by
  unfold test at *
  apply List.all_eq_true.mpr
  intro x hx
  have t := List.all_eq_true.mp (h ⟨x,List.mem_range.mp hx⟩) 0 (List.mem_range.mpr (by decide))
  simpa only [zero_add,Nat.add_zero] using t

theorem checkLookup {B : Rates} {C : Columns} (h : ∀ x : Fin 9, test B C x.val 1 = true) :
    lookup C B = B := lookupEq (join h)

#print axioms checkLookup
end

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

theorem test_merge {B : Rates} {C : Columns} {lo a b : ℕ}
    (ha : test B C lo a = true) (hb : test B C (lo + a) b = true) :
    test B C lo (a + b) = true := by
  unfold test at *
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  by_cases h : j < a
  · exact List.all_eq_true.mp ha j (List.mem_range.mpr h)
  · have e := List.all_eq_true.mp hb (j - a) (List.mem_range.mpr (by omega))
    rwa [show lo + a + (j - a) = lo + j by omega] at e
#print axioms test_merge

theorem cut_all {B : Rates} {C : Columns} (h : test B C 0 9 = true) :
    ∀ i : Fin 9, test B C i.val 1 = true :=
  fun i => cut h i.val (Nat.zero_le _) (by omega)
#print axioms cut_all

abbrev tm {B : Rates} {C : Columns} {lo a b : ℕ} := @test_merge B C lo a b

end Alias29.PairLite.Tape.P1
