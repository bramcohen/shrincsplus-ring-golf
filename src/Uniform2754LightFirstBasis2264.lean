/-! UNTESTED. Basis for the width 64 first stream at load 22, as `firstPair21`. The weights are the entries 8 and 22 of the
pooled bank 2, the unit is the matching entry of `warmUnit`, and the width is `64`. `firstPair22W64_pos` states both cuts are positive.
No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def firstPair22W64 : Nat × Nat :=
  let d := 596693009720110395494717960980047118663787841796875 *
    13180874675304041315979012426380311070 *
    2159661503981378052438644911286254439449541504683349114880
  let f := 10000 * 6839696266108129913239373362133774791326042429587456 *
    138562606261562150830586294365065694392079807061119119392768
  ((f * 64^22 + d - 1)/d, (f * 2^192 + d - 1)/d)

theorem firstPair22W64_pos : 0 < firstPair22W64.1 ∧ 0 < firstPair22W64.2 := by
  decide +kernel

#print axioms firstPair22W64_pos
end WarmCore.Intake.Light.Stream
