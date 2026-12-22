import Uniform2754LightTraceRows

/-! UNTESTED. `TraceRows.ofSeven` builds the rows of a setup from its seven saved states `h0 .. h6` of a stream (the occupancies
`w0 .. w6` and debts `d0 .. d6`), with no repeated state checks: the saved facts are the only input. `pick7` selects the entry
of stage `j : Fin 7`. No `sorry`. -/
namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light

def pick7 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) (j : Fin 7) : α :=
  if j.val = 0 then a0 else if j.val = 1 then a1 else if j.val = 2 then a2
  else if j.val = 3 then a3 else if j.val = 4 then a4 else if j.val = 5 then a5 else a6

def TraceRows.ofSeven {z : Setup} (w0 w1 w2 w3 w4 w5 w6 : Occupancy)
    (d0 d1 d2 d3 d4 d5 d6 : Nat → Nat)
    (h0 : Stream.Saved z 0 w0 d0) (h1 : Stream.Saved z 1 w1 d1) (h2 : Stream.Saved z 2 w2 d2)
    (h3 : Stream.Saved z 3 w3 d3) (h4 : Stream.Saved z 4 w4 d4) (h5 : Stream.Saved z 5 w5 d5)
    (h6 : Stream.Saved z 6 w6 d6) : TraceRows z where
  seen := pick7 w0 w1 w2 w3 w4 w5 w6
  debt := pick7 d0 d1 d2 d3 d4 d5 d6
  valid := by
    intro j
    obtain ⟨j, hj⟩ := j
    have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6

end Uniform2754.LightNumericBill
