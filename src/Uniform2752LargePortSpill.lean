import Uniform2752LargePort
import Amount

/-!
# One weighted middle spill for the 51 live pairs below 46

See docs/reduction/Uniform2754WorkerThreeDeepFull.md §3. The q/512
factor applies only to the 13-center term. Sum the rational costs before
taking an integer upper bound. The comparison with the physical spill
remains a separate hypothesis.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Finset
open scoped Classical
noncomputable section

def middleSpill (k : Fin 3) (q : ℕ) : ℚ :=
  let u : ℚ := 16 * 2^k.val
  (q.choose 34 : ℚ) / u^34 + (q.choose 19 : ℚ) / (16*u)^19 +
    (q : ℚ) / 512 * (10 * q.choose 13 / (2048 : ℚ)^13) +
    11 * q.choose 15 / (1024 : ℚ)^15

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem spillTotal : below (fun k q => W k q * middleSpill k q) ≤ 21242 := by
  have cap : (∑ k : Fin 3, ∑ i ∈ range 98,
      if (28 < i+1 ∧ i+1 < edgeCut k) ∧ i+1 < 46 then W k (i+1) * middleSpill k (i+1)
      else 0) ≤ 21242 := by
    unfold middleSpill
    simp_rw [_root_.Short2755.Primary.Grid.Join.CoverageSplit.Rare.fastEq]
    decide +kernel
  refine le_trans (le_of_eq ?_) cap
  unfold below
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  unfold live
  split_ifs <;> rfl

theorem spillCap (p : Prices)
    (h : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      p.spill k (i+1) ≤ middleSpill k (i+1)) :
    below (fun k q => W k q * p.spill k q) ≤ 21242 := by
  refine le_trans ?_ spillTotal
  refine below_mono fun k i hi hl hq => ?_
  exact mul_le_mul_of_nonneg_left (h k i hi hl hq) (W_nonneg k (i+1))

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
