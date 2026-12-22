import JoinedAgeGate

/-! UNTESTED. One packed mass per colored window. The constant digit
is implicit and all remaining digits use the reduced stride. -/
namespace Uniform2754.LightPositiveBatch
open JoinedAge.Gate

abbrev Data := Nat → Nat → Nat → Nat → Nat → Nat → Nat

def positiveAt (D N r y z a c : Nat) (data : Nat → Nat → Nat) :=
  let R := base D N r 0 0 y z a c
  let packed := mass D N r 0 0 y z a c R (R^(r+1))
  (List.range r).all fun m =>
    (List.range (m+1+1)).all fun e =>
      data (m+1) e == packed / R^(e+(r+1)*(m+1-e)) % R

def tags (n : Nat) := if n = 0 then 1 else 4

def batch (D N r : Nat) (limit : Nat → Nat → Nat) (T : Data) :=
  (List.range (r+1)).all fun y =>
  (List.range (r-y+1)).all fun z =>
  (List.range (tags y)).all fun a =>
  (List.range (limit a z)).all fun c =>
    positiveAt D N r y z a c (T y z a c)

theorem positiveAt_iff (D N r y z a c : Nat) (data : Nat → Nat → Nat) :
    positiveAt D N r y z a c data = true ↔
      ∀ m < r, ∀ e < m+1+1, data (m+1) e =
        word D N r 0 0 y z a c (e+(r+1)*(m+1-e)) := by
  simp only [positiveAt, List.all_eq_true, List.mem_range, beq_iff_eq, word]

#print axioms positiveAt_iff
end Uniform2754.LightPositiveBatch
