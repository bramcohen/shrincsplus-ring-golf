/-! UNTESTED. Basis for the width sixteen first stream at load twenty-one, as `firstPair20`. The weights are the entries 8
and 21 of `Alias29Pooled.bank 0`, the unit is the first entry of `warmUnit`, and the width is `16`. `firstPair21_pos` states
both cuts are positive. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def firstPair21 : Nat × Nat :=
  let d := 596693009720110395494717960980047118663787841796875 *
    1451620027935089449903377373157061747485 *
    1417064116318271891734253266320563949412274829497309593600
  let f := 10000 * 6839696266108129913239373362133774791326042429587456 *
    181197824681511503543562224137045578808534524440398901805056
  ((f * 16^21 + d - 1)/d, (f * 2^192 + d - 1)/d)

theorem firstPair21_pos : 0 < firstPair21.1 ∧ 0 < firstPair21.2 := by
  decide +kernel

#print axioms firstPair21_pos
end WarmCore.Intake.Light.Stream
