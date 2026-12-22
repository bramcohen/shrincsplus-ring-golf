/-! UNTESTED. Basis for the width 64 first stream at load twenty-one, as `firstPair32` at load twenty. The weights are
the entries 8 and 21 of the pooled bank for this width, the unit is the matching entry of `warmUnit`, and the width is
`64`. `firstPair21W64_pos` states both cuts are positive. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def firstPair21W64 : Nat × Nat :=
  let d := 596693009720110395494717960980047118663787841796875 *
    13180874675304041315979012426380311070 *
    4277953983404401845499283788204586606790763466712303009792
  let f := 10000 * 6839696266108129913239373362133774791326042429587456 *
    138562606261562150830586294365065694392079807061119119392768
  ((f * 64^21 + d - 1)/d, (f * 2^192 + d - 1)/d)

theorem firstPair21W64_pos : 0 < firstPair21W64.1 ∧ 0 < firstPair21W64.2 := by
  decide +kernel

#print axioms firstPair21W64_pos
end WarmCore.Intake.Light.Stream
