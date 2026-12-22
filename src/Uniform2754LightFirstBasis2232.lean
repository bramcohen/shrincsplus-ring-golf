/-! UNTESTED. Basis for the width 32 first stream at load 22, as `firstPair21`. The weights are the entries 8 and 22 of the
pooled bank 1, the unit is the matching entry of `warmUnit`, and the width is `32`. `firstPair22W32_pos` states both cuts are positive.
No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def firstPair22W32 : Nat × Nat :=
  let d := 596693009720110395494717960980047118663787841796875 *
    445336770853028470707444345112979253508 *
    1941897407579857004352612380891046727647352578999222009856
  let f := 10000 * 6839696266108129913239373362133774791326042429587456 *
    142730413761407673519624859002103668715596266216665397592064
  ((f * 32^22 + d - 1)/d, (f * 2^192 + d - 1)/d)

theorem firstPair22W32_pos : 0 < firstPair22W32.1 ∧ 0 < firstPair22W32.2 := by
  decide +kernel

#print axioms firstPair22W32_pos
end WarmCore.Intake.Light.Stream
