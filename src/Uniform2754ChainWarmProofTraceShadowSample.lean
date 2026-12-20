import Uniform2754ChainWarmProofTraceShadowFold

/-!
UNTESTED draft (not built by the author). Build after `...TraceShadowFold`.

Monotonicity of the arithmetic half of the middle of a stream-machine stage:

* `sample_mono`: `Flow.sample` (ceiling division of the extracted digit by `a^(q-s)`) is monotone in
  the occupancy, under the carry-free hypotheses `h1`, `h2` (the extracted digit of the packed
  `aged` bank is the coefficient of `foldPoly`; this is what `guards` / `ShadowDigits.part_evalL`
  provide).
* `feed_mono`, `entries_mono`: `Intake.feed` / `Intake.entries` are monotone in the sample table.
-/

namespace WarmCore.Intake.Light

open WarmCore.Token WarmCore.Intake

theorem sample_mono (W W' : Occupancy)
    (hW : ∀ k i g c F G C, W k i g c F G C ≤ W' k i g c F G C)
    (q a b k i g F G m : Nat)
    (h1 : WarmCore.Bits.part 1024 (Flow.aged W q a b k i g F G) m
      = (foldPoly W q a b k i g F G).coeff m)
    (h2 : WarmCore.Bits.part 1024 (Flow.aged W' q a b k i g F G) m
      = (foldPoly W' q a b k i g F G).coeff m) :
    Flow.sample W q a b k i g F G m ≤ Flow.sample W' q a b k i g F G m := by
  unfold Flow.sample
  dsimp only
  rw [h1, h2]
  apply Nat.div_le_div_right
  apply Nat.add_le_add_right
  exact foldPoly_coeff_mono W W' hW q a b k i g F G m

#print axioms sample_mono

theorem feed_mono (v v' : Samples)
    (hv : ∀ k i g F G m, v k i g F G m ≤ v' k i g F G m)
    (l i g F G n t h : Nat) :
    feed v l i g F G n t h ≤ feed v' l i g F G n t h := by
  unfold feed
  split_ifs
  · exact Nat.le_refl _
  · exact Nat.mul_le_mul (Nat.le_refl _) (hv _ _ _ _ _ _)

#print axioms feed_mono

theorem entries_mono (v v' : Samples)
    (hv : ∀ k i g F G m, v k i g F G m ≤ v' k i g F G m)
    (l i g F G n t : Nat) :
    entries v l i g F G n t ≤ entries v' l i g F G n t := by
  unfold entries
  rw [accumulate_eq_sum, accumulate_eq_sum]
  exact Finset.sum_le_sum fun h _ => feed_mono v v' hv l i g F G n t h

#print axioms entries_mono

end WarmCore.Intake.Light
