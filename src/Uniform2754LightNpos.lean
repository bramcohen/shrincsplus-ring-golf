/-! UNTESTED. Init-only values of the three width-class position counts used by `commonPrice`.
`nposFixed t` is `2^18 * (deep-and-shallow pair count)`: `960 * 312` pairs for class 0,
`960 * 100 + 32 * 312` for class 1 and `32 * 100` for the rest, all times `2^18`.
`npos_zero`, `npos_one` and `npos_two` give the literals, and `nposFixed_ge_two` that every later class
equals class 2. No `sorry`. -/
namespace Uniform2754.LightNpos

def nposFixed : Nat → Nat
  | 0 => 2^18 * (960 * 312)
  | 1 => 2^18 * (960 * 100 + 32 * 312)
  | _ => 2^18 * (32 * 100)

theorem npos_zero : nposFixed 0 = 78517370880 := by decide
theorem npos_one : nposFixed 1 = 27783069696 := by decide
theorem npos_two : nposFixed 2 = 838860800 := by decide

theorem nposFixed_ge_two (t : Nat) (ht : 2 ≤ t) : nposFixed t = 838860800 := by
  match t, ht with
  | n+2, _ => rfl

#print axioms npos_zero
#print axioms npos_one
#print axioms npos_two
#print axioms nposFixed_ge_two
end Uniform2754.LightNpos
