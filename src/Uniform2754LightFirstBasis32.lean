/-! UNTESTED. Basis for the width thirty-two first stream at load twenty, as `firstPair20` for width sixteen. The weights
are the entries 8 and 20 of `Alias29Pooled.bank 1`, the unit is the second entry of `warmUnit`, and the width is `32`.
`firstPair32_pos` states both cuts are positive. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def firstPair32 : Nat × Nat :=
  let d := 596693009720110395494717960980047118663787841796875 *
    445336770853028470707444345112979253508 *
    7415777790887329752301454811898789745900570236309064384512
  let f := 10000 * 6839696266108129913239373362133774791326042429587456 *
    142730413761407673519624859002103668715596266216665397592064
  ((f * 32^20 + d - 1)/d, (f * 2^192 + d - 1)/d)

theorem firstPair32_pos : 0 < firstPair32.1 ∧ 0 < firstPair32.2 := by
  decide +kernel

#print axioms firstPair32_pos
end WarmCore.Intake.Light.Stream
