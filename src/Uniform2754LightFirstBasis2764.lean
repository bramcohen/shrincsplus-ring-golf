/-! UNTESTED. Basis for the width 64 first stream at load 27, as `firstPair21`. The weights are the entries 8 and 27 of the
pooled bank 2, the unit is the matching entry of `warmUnit`, and the width is `64`. `firstPair27W64_pos` states both cuts are positive.
No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def firstPair27W64 : Nat × Nat :=
  let d := 596693009720110395494717960980047118663787841796875 *
    13180874675304041315979012426380311070 *
    37673050206855342753312821404785049322769426004087668736
  let f := 10000 * 6839696266108129913239373362133774791326042429587456 *
    138562606261562150830586294365065694392079807061119119392768
  ((f * 64^27 + d - 1)/d, (f * 2^192 + d - 1)/d)

theorem firstPair27W64_pos : 0 < firstPair27W64.1 ∧ 0 < firstPair27W64.2 := by
  decide +kernel

#print axioms firstPair27W64_pos
end WarmCore.Intake.Light.Stream
