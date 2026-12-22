import Uniform2754LightPositiveBatch

/-! UNTESTED. On-demand data for the positive batch: `computedData D N r y z a c n e` is the digit read from
the same packed mass that `positiveAt` tests, so `positiveAt_computed` holds by construction and
`batch_computed` gives the whole batch for one rate with no literal tables. `computedData_eq_word` ties the
computed digit to the arrival word. Init-only imports. No `sorry`. -/
namespace Uniform2754.LightPositiveBatch
open JoinedAge.Gate

def computedData (D N r y z a c : Nat) : Nat → Nat → Nat := fun n e =>
  let R := base D N r 0 0 y z a c
  let packed := mass D N r 0 0 y z a c R (R^(r+1))
  packed / R^(e+(r+1)*(n-e)) % R

def computedTables (D N r : Nat) : Data := fun y z a c => computedData D N r y z a c

theorem computedData_eq_word (D N r y z a c n e : Nat) :
    computedData D N r y z a c n e = word D N r 0 0 y z a c (e+(r+1)*(n-e)) := by
  simp only [computedData, word]

theorem positiveAt_computed (D N r y z a c : Nat) :
    positiveAt D N r y z a c (computedData D N r y z a c) = true := by
  simp only [positiveAt, computedData, List.all_eq_true, beq_self_eq_true, implies_true]

theorem batch_computed (D N r : Nat) (limit : Nat → Nat → Nat) :
    batch D N r limit (computedTables D N r) = true := by
  simp only [batch, List.all_eq_true]
  intro y _ z _ a _ c _
  exact positiveAt_computed D N r y z a c

#print axioms computedData_eq_word
#print axioms positiveAt_computed
#print axioms batch_computed
end Uniform2754.LightPositiveBatch
