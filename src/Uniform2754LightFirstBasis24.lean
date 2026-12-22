/-! UNTESTED. Basis for the width 16 first stream at load 24, as `firstPair21`. The weights are the entries 8 and 24 of the
pooled bank 0, the unit is the matching entry of `warmUnit`, and the width is `16`. `firstPair24_pos` states both cuts are positive.
No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def firstPair24 : Nat × Nat :=
  let d := 596693009720110395494717960980047118663787841796875 *
    1451620027935089449903377373157061747485 *
    116445397459794068890677059785267284395103236035839000576
  let f := 10000 * 6839696266108129913239373362133774791326042429587456 *
    181197824681511503543562224137045578808534524440398901805056
  ((f * 16^24 + d - 1)/d, (f * 2^192 + d - 1)/d)

theorem firstPair24_pos : 0 < firstPair24.1 ∧ 0 < firstPair24.2 := by
  decide +kernel

#print axioms firstPair24_pos
end WarmCore.Intake.Light.Stream
