import Alias29PkExecution

/-! UNTESTED. The actual keygen cycle envelope is far below the cycle limit: `Cycles.keygen` is
a closed numeral about 1.7e8 against `2^36`. So the existing `same` predicate, whose last conjunct is
`e.cycles ≤ Cycles.keygen`, already gives the strict `e.cycles < CYCLE_LIMIT` that a termination
statement needs. -/

namespace Alias29.Images.Pk
open ShrincsGolf ShrincsGolf.Riscv

theorem keygen_cycles_lt : Alias29.Cycles.keygen < CYCLE_LIMIT := by
  unfold CYCLE_LIMIT
  decide +kernel

theorem same_cycles_lt {e : Execution} {pk : PublicKey} {b q : Nat} (h : same e pk b q) :
    e.cycles < CYCLE_LIMIT := by
  obtain ⟨_, _, _, _, _, _, _, lim⟩ := h
  exact lt_of_le_of_lt lim keygen_cycles_lt

#print axioms keygen_cycles_lt
end Alias29.Images.Pk
