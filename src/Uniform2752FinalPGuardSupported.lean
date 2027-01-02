import Uniform2752FinalPGuardBank
import Uniform2752FinalPProductStore

/-!
# The caller's range gives the bank's hypotheses

`hGV2` (in `Uniform2752FinalPModelTermV2.cstPhysV2_term`) ranges over states with `Supported q 11 s`
and `r ≤ 48`. `Supported` (`Uniform2752FinalPProductStore`, note A33 1.2) contains `s.k ≤ min q 8`
as a conjunct, and its `Mix.count s ≤ min q 9` gives `s.w ≤ q - s.k - s.x - s.y - s.h`. So the
two hypotheses of `CellCommon.guardRun` hold at every state the sum ranges over, at every block
`j`, and `guardRun_supported` drops them.

Hypotheses, satisfiable together: `Supported q j s` and `r ≤ 48`, for instance `q = 1`,
`j = 11`, `s = ⟨1, 0, 0, 0, 0⟩`, `r = 0`.
-/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product
open Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29

theorem Supported.w_le_slack {q j : ℕ} {s : ChainCompact.Mix.State} (h : Supported q j s) :
    s.w ≤ q - s.k - s.x - s.y - s.h := by
  have hc := h.count_le
  unfold ChainCompact.Mix.count at hc
  have : min q 9 ≤ q := min_le_left _ _
  omega

theorem guardRun_supported (q j : ℕ) (s : ChainCompact.Mix.State) (hs : Supported q j s)
    (r : ℕ) (hr : r ≤ 48) :
    2^40 * Saturate.run
        (fun t => PhysicalRanks.cellGuardFee s.k t (laneTheta q s.k r))
        (PhysicalRanks.probs
          (PhysicalRanks.rates s.h s.w (q - s.k - s.x - s.y - s.h - s.w))) 0 ≤
      (CellCommon.guardNumWith q (CellCommon.buildGuardFeeBank q) s r : ℚ) /
        CellCommon.guardDen q s :=
  CellCommon.guardRun q s r hs.k_le hr hs.w_le_slack

end Uniform2754.ChainDetailed.Product
