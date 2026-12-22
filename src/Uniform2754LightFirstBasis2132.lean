/-! UNTESTED. Basis for the width 32 first stream at load twenty-one, as `firstPair32` at load twenty. The weights are
the entries 8 and 21 of the pooled bank for this width, the unit is the matching entry of `warmUnit`, and the width is
`32`. `firstPair21W32_pos` states both cuts are positive. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def firstPair21W32 : Nat × Nat :=
  let d := 596693009720110395494717960980047118663787841796875 *
    445336770853028470707444345112979253508 *
    3884124910212953467439527807081325204402395375916780879872
  let f := 10000 * 6839696266108129913239373362133774791326042429587456 *
    142730413761407673519624859002103668715596266216665397592064
  ((f * 32^21 + d - 1)/d, (f * 2^192 + d - 1)/d)

theorem firstPair21W32_pos : 0 < firstPair21W32.1 ∧ 0 < firstPair21W32.2 := by
  decide +kernel

#print axioms firstPair21W32_pos
end WarmCore.Intake.Light.Stream
