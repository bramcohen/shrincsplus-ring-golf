import Uniform2754LightLiveTile

/-! UNTESTED. Init-only numeric tile for the last stage cap (stage 7: `capTile` with the last-source value).
`liveLastTile q D k x p value row` loops over the `y`, `z` counts and the three tags of the window with fixed
`k` and `x`; for each side `h` it compares `value h k x y z a c d` with the cap row entry
`row (64 * group + (16 * a + 4 * c + d))` times the scale `liveScale`, or accepts a zero scale. `value`
receives the seven window coordinates, so no window structure is needed. No `sorry`. -/
namespace Uniform2754.LightPriceDigits

def rangeSize (x : Nat) : Nat := if x = 0 then 1 else 4

def liveLastTile (q D k x : Nat) (p : Nat → Nat → Nat)
    (value : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (row : Nat → Nat) : Bool :=
  (List.range (q-k-x+1)).all fun y =>
  (List.range (q-k-x-y+1)).all fun z =>
  (List.range (rangeSize x)).all fun a =>
  (List.range (rangeSize y)).all fun c =>
  (List.range (rangeSize z)).all fun d =>
    let test := fun (h : Bool) =>
      decide (liveScale q D k x y z p h = 0 ∨
        value h k x y z a c d ≤
          row (64*(3*h.toNat + min k 2) + (16*a+4*c+d)) * liveScale q D k x y z p h)
    test false && test true

theorem rangeSize_le (x : Nat) : rangeSize x ≤ 4 := by
  unfold rangeSize
  split <;> omega

#print axioms rangeSize_le
end Uniform2754.LightPriceDigits
