/-! UNTESTED. Basis for the width sixty-four first stream at load twenty, as `firstPair20` and `firstPair32`. The weights
are the entries 8 and 20 of `Alias29Pooled.bank 2`, the unit is the third entry of `warmUnit`, and the width is `64`.
`firstPair64_pos` states both cuts are positive. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def firstPair64 : Nat × Nat :=
  let d := 596693009720110395494717960980047118663787841796875 *
    13180874675304041315979012426380311070 *
    8088782247885908635389746765575010316675510145925546770432
  let f := 10000 * 6839696266108129913239373362133774791326042429587456 *
    138562606261562150830586294365065694392079807061119119392768
  ((f * 64^20 + d - 1)/d, (f * 2^192 + d - 1)/d)

theorem firstPair64_pos : 0 < firstPair64.1 ∧ 0 < firstPair64.2 := by
  decide +kernel

#print axioms firstPair64_pos
end WarmCore.Intake.Light.Stream
