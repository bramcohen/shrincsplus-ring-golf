import Uniform2754IncompleteD1Pascal
import Uniform2754IncompleteD1MaskRoute

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem partitionCount (m : Marks) (h : ℕ) :
    (partitionMarks m h).length = m.active.length.choose h := by
  let f : ℕ → ℚ := fun i => if i = h then 1 else 0
  have eq (xs : List Marks) :
      (↑(xs.filter (fun z => z.active.length == h)).length : ℚ) =
        (xs.map fun z => binomial 0 (fun i => f (i+z.active.length))).sum := by
    induction xs with
    | nil => simp
    | cons z zs ih =>
      rw [List.filter_cons,List.map_cons,List.sum_cons,←ih]
      by_cases yes : z.active.length = h
      · simp [yes,binomial,f,add_comm]
      simp [yes,binomial,f]
  apply Nat.cast_injective (R:=ℚ)
  rw [partitionMarks,eq,splitBinomial,Nat.zero_add,binomial]
  by_cases le : h ≤ m.active.length
  · simp [f,mem_range]
    omega
  simp [f,mem_range,Nat.choose_eq_zero_of_lt (by omega : m.active.length < h)]

#print axioms partitionCount
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
