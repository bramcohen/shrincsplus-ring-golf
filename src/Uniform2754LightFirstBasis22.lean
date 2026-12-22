/-! UNTESTED. Basis for the width sixteen first stream at load twenty-two, as `firstPair21`. The weights are the entries 8
and 22 of `Alias29Pooled.bank 0`, the unit is the first entry of `warmUnit`, and the width is `16`. `firstPair22_pos` states
both cuts are positive. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def firstPair22 : Nat × Nat :=
  let d := 596693009720110395494717960980047118663787841796875 *
    1451620027935089449903377373157061747485 *
    643672589130723061516164471427228855090046314309578915840
  let f := 10000 * 6839696266108129913239373362133774791326042429587456 *
    181197824681511503543562224137045578808534524440398901805056
  ((f * 16^22 + d - 1)/d, (f * 2^192 + d - 1)/d)

theorem firstPair22_pos : 0 < firstPair22.1 ∧ 0 < firstPair22.2 := by
  decide +kernel

#print axioms firstPair22_pos
end WarmCore.Intake.Light.Stream
