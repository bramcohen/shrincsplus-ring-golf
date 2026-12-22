/-! Basis for the first late stream. The load 8 and 20 weights are
the two entries of Alias29Pooled.bank 0. The rate and first unit
come from the same public setup as WarmCuts. -/
namespace WarmCore.Intake.Light.Stream

def firstPair20 : Nat × Nat :=
  let d := 596693009720110395494717960980047118663787841796875 *
    1451620027935089449903377373157061747485 *
    2977903363871563733957222819023384245512018632332917342208
  let f := 10000 * 6839696266108129913239373362133774791326042429587456 *
    181197824681511503543562224137045578808534524440398901805056
  ((f * 16^20 + d - 1)/d, (f * 2^192 + d - 1)/d)

theorem firstPair20_pos : 0 < firstPair20.1 ∧ 0 < firstPair20.2 := by
  decide +kernel

#print axioms firstPair20_pos
end WarmCore.Intake.Light.Stream
