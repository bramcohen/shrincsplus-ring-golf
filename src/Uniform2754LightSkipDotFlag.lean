import Uniform2754LightEntriesFlag

/-! UNTESTED. The skipped dot product of the fast stage one sample vanishes where the `G` slot is one: by `skipDot_fast` it is
the sparse dot product of the entries, every entry is zero by `entries_flag_one`, and `Sparse.times` of zero is zero.
No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
open Token

theorem skipDot_flag_one (s : Setup) (a b l i g F : Nat) (A : Sheet) :
    skipDot (fastSample s a b) l i g F 1 A = 0 := by
  rw [skipDot_fast]
  unfold Sparse.dotProd
  apply Flow.accumulate_eq_zero_of
  intro n
  apply Flow.accumulate_eq_zero_of
  intro t
  rw [entries_flag_one s a b l i g F n t]
  simp [Sparse.times]

#print axioms skipDot_flag_one
end WarmCore.Intake.Light.Stream
