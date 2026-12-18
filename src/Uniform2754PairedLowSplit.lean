import Uniform2754PairedLowCacheEq
namespace Alias29.PairLite.Tape.P1
set_option maxHeartbeats 1000000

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
end Alias29.PairLite.Tape.P1
