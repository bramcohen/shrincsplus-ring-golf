import Uniform2754LightCompactReceipt
import Uniform2754LightStripFree

/-! UNTESTED. Stage one, intermediate and final bounds unified at `traceSum_cases_le`, for any strip inputs `d`: the stage one bound by one compact witness
per column, the clipped late bound with its prefix and suffix ceilings for `k < 10`, and the tail bound for `10 <= k` with the zero wild shortcut. No
terminal theorem is restated. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost

/-- UNTESTED. The per-`k` trace bound from the three kinds of witnesses. -/
theorem traceSum_active_le (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (b bound : Nat) (hb : 1 ≤ b)
    (initial : b = 1 → ∃ (dC : Nat → StripInputs) (ceilX : Nat → Nat),
      (∀ x, x < q+1-k → initialCell q i k d x = initialCell q i k (dC x) x) ∧
      (∀ x, x < q+1-k → initialCell q i k (dC x) x ≤ ceilX x) ∧ sumTo ceilX (q+1-k) ≤ bound)
    (late : 1 < b → k < 10 → ∃ (ceil1 : Nat → Nat) (cap1 : Nat) (ceil2 : Nat → Nat) (cap2 : Nat),
      (∀ x, x < min (q+1-k) (10-k) → stripCell q i k d b x ≤ ceil1 x) ∧
      sumTo ceil1 (min (q+1-k) (10-k)) ≤ cap1 ∧
      (d.wild b ≠ 0 → ∀ j, j < (q+1-k) - min (q+1-k) (10-k) → bareCell q i k d b (min (q+1-k) (10-k) + j) ≤ ceil2 j) ∧
      (d.wild b ≠ 0 → sumTo ceil2 ((q+1-k) - min (q+1-k) (10-k)) ≤ cap2) ∧
      cap1 + d.wild b * cap2 ≤ bound)
    (tail : 1 < b → 10 ≤ k → ∃ (ceilT : Nat → Nat) (capT : Nat),
      (d.wild b ≠ 0 → ∀ j, j < q+1-k → bareCell q i k d b j ≤ ceilT j) ∧
      (d.wild b ≠ 0 → sumTo ceilT (q+1-k) ≤ capT) ∧ d.wild b * capT ≤ bound) :
    traceSum q i k d b ≤ bound := by
  apply traceSum_cases_le q i k d b bound _ _ _ hb
  · intro h1
    obtain ⟨dC, ceilX, hc, hk, hs⟩ := initial h1
    subst h1
    exact traceSum_one_perColumn_le q i k d dC ceilX bound hc hk hs
  · intro h1 hk10
    obtain ⟨c1, p1, c2, p2, hk1, hs1, hk2, hs2, hfin⟩ := late h1 hk10
    exact Nat.le_trans (traceSum_late_le q i k d b h1 c1 p1 c2 p2 hk1 hs1 hk2 hs2) hfin
  · intro h1 hk10
    obtain ⟨cT, pT, h1', h2', hfin⟩ := tail h1 hk10
    exact Nat.le_trans (traceSum_tail_le q i k d b hk10 h1 cT pT h1' h2') hfin

#print axioms traceSum_active_le
end Uniform2754.LightNumericBill
