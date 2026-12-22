import Uniform2754LightStripPack

/-! UNTESTED. Init-only. The saved-strip test for the packed cache from per-row digit certificates:
`testSaved_stripCacheOf` derives `testSaved q i k d (stripCacheOf q pc) = true` for `k <= q` from
`unpackFast w packed k = traceSum q i k (d.inputs k) b` for each stage `b` in `1..7` whose row has positive width.
Absent rows (width zero) are never checked. No `sorry`. -/
namespace Uniform2754.LightLiveFit
open _root_.Uniform2754.LightNumericBill (JointStrip testSaved traceSum)

theorem testSaved_stripCacheOf (q : Nat) (i : Fin 3) (k : Nat) (d : JointStrip)
    (pc : Nat → Fin 3 → Nat × Nat) (hk : k ≤ q)
    (h : ∀ b, 1 ≤ b → b ≤ 7 → 0 < (pc b i).1 →
      unpackFast (pc b i).1 (pc b i).2 k = traceSum q i k (d.inputs k) b) :
    testSaved q i k d (stripCacheOf q pc) = true := by
  simp only [testSaved, List.all_eq_true, List.mem_range]
  intro j hj
  by_cases hz : (pc (j+1) i).1 = 0
  · rw [stripCacheOf_absent q pc (j+1) i hz k]
  · have hs : stripCacheOf q pc (j+1) i k = some (unpackFast (pc (j+1) i).1 (pc (j+1) i).2 k) := by
      unfold stripCacheOf
      rw [if_neg (by omega)]
    rw [hs]
    simp only [decide_eq_true_eq]
    exact h (j+1) (by omega) (by omega) (Nat.pos_of_ne_zero hz)

#print axioms testSaved_stripCacheOf
end Uniform2754.LightLiveFit
