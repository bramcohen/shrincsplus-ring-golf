/-! UNTESTED. Basis for the width 16 first stream at load 27, as `firstPair21`. The weights are the entries 8 and 27 of the
pooled bank 0, the unit is the matching entry of `warmUnit`, and the width is `16`. `firstPair27_pos` states both cuts are positive.
No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def firstPair27 : Nat × Nat :=
  let d := 596693009720110395494717960980047118663787841796875 *
    1451620027935089449903377373157061747485 *
    6621247046085886813066198434552912111501864365946044416
  let f := 10000 * 6839696266108129913239373362133774791326042429587456 *
    181197824681511503543562224137045578808534524440398901805056
  ((f * 16^27 + d - 1)/d, (f * 2^192 + d - 1)/d)

theorem firstPair27_pos : 0 < firstPair27.1 ∧ 0 < firstPair27.2 := by
  decide +kernel

#print axioms firstPair27_pos
end WarmCore.Intake.Light.Stream
