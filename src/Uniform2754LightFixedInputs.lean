import Uniform2754LightNumericBill

/-! UNTESTED. Init-only closed formulas for the fixed inputs of the numeric bill: the load width
`16 * 2^i`, the sixteenfold stage radix (`255`, `1445` or `2025` by stage band) and the stage rate
`4096 * (u - 1)`, `8192 * (u - 1)`, `131072 * (u - 1)` or `4096` by stage. `fixedInputs` fills the
`width`, `radix16` and `rate` fields of `Inputs` from them, leaving the data fields to the caller.
No `sorry`. -/
namespace Uniform2754.LightNumericBill

def fixedWidth (i : Fin 3) : Nat := 16 * 2^i.val

def fixedRadix16 (b : Nat) : Nat :=
  16 * (if b < 2 then 255 else if b < 8 then 1445 else 2025)

def fixedRateAt (u b : Nat) : Nat :=
  if b ≤ 2 then 4096*(u-1) else
    if b = 3 then 8192*(u-1) else if b = 4 then 131072*(u-1) else 4096

def fixedRate (i : Fin 3) (b : Nat) : Nat := fixedRateAt (fixedWidth i) b

def fixedInputs (weight : Fin 3 → Nat × Nat) (base : Fin 3 → Nat → Nat → Nat)
    (hits : Fin 3 → Nat → Nat) (amount : Nat → Fin 3 → Nat) : Inputs where
  width := fixedWidth
  rate := fixedRate
  radix16 := fixedRadix16
  weight := weight
  base := base
  hits := hits
  amount := amount

theorem fixedWidth_pos (i : Fin 3) : 0 < fixedWidth i := by
  unfold fixedWidth
  exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)

theorem fixedRadix16_pos (b : Nat) : 0 < fixedRadix16 b := by
  by_cases h1 : b < 2
  · simp [fixedRadix16, h1]
  · by_cases h2 : b < 8 <;> simp [fixedRadix16, h1, h2]

#print axioms fixedWidth_pos
#print axioms fixedRadix16_pos
end Uniform2754.LightNumericBill
