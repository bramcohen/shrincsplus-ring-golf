/-! UNTESTED. Basis for the width 16 first stream at load 23, as `firstPair21`. The weights are the entries 8 and 23 of the
pooled bank 0, the unit is the matching entry of `warmUnit`, and the width is `16`. `firstPair23_pos` states both cuts are positive.
No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def firstPair23 : Nat × Nat :=
  let d := 596693009720110395494717960980047118663787841796875 *
    1451620027935089449903377373157061747485 *
    279663233146990443863592386024567395470635686024894742528
  let f := 10000 * 6839696266108129913239373362133774791326042429587456 *
    181197824681511503543562224137045578808534524440398901805056
  ((f * 16^23 + d - 1)/d, (f * 2^192 + d - 1)/d)

theorem firstPair23_pos : 0 < firstPair23.1 ∧ 0 < firstPair23.2 := by
  decide +kernel

#print axioms firstPair23_pos
end WarmCore.Intake.Light.Stream
