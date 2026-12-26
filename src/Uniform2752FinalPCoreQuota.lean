import Alias29ContactsTarget
import Uniform2752FinalPQuotaSum

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart; A40 6.1): the quota bounds on the cores of a root site.
For every `k : Fin 3` and helper tickets `a : H → Ticket`, with `helpers k a` the helper tapes
(Alias29ContactsActual 17), `coreWord k` the injective word of a core (Alias29ContactsTarget 47):
* `coreQuotaSum_le_one`: `∑ z : Core k, quota (helpers k a) (coreWord k z) ≤ 1`
  (`coreInj` makes the sum a sum over the image, which `quotaSum_le_one` bounds by 1).
* `siteQuotaSum_le`: for a root site `s₀` below 2049, the quotas of the `2^44` cores `(s₀, b)`
  sum to at most `(helpers k a).count (0, s₀) / card H`
  (`creditSum`, Alias29Tree 42, in the definition `quota = share ..`).
The hypotheses are jointly satisfiable: any `k`, any nonempty `H` and any `a`
(the second theorem needs only `s₀.val < 2049`; the sheet's `0 < card H` is not used). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

variable {H : Type} [Fintype H] [DecidableEq H]

theorem coreQuotaSum_le_one (k : Fin 3) (a : H → Ticket) :
    ∑ z : Core k, quota (helpers k a) (coreWord k z) ≤ 1 := by
  rw [← sum_image (f := fun w => quota (helpers k a) w) (coreInj k).injOn]
  refine (sum_le_univ_sum_of_nonneg fun w => quota_nonneg (helpers k a) w).trans ?_
  exact quotaSum_le_one (helpers k a)

theorem siteQuotaSum_le (k : Fin 3) (a : H → Ticket) (s₀ : Fin (Event.width k))
    (hs₀ : s₀.val < 2049) :
    ∑ b : Bits 44, quota (helpers k a) (⟨s₀.val, hs₀⟩, b) ≤
      ((helpers k a).count (0, ⟨s₀.val, hs₀⟩) : ℚ) / (Fintype.card H : ℚ) := by
  unfold quota share
  rw [← sum_div]
  gcongr
  exact creditSum (helpers k a).count Short2755.Primary.RootGame.Alias29.advance 44
    (Short2755.Primary.RootGame.Alias29.start ⟨s₀.val, hs₀⟩)

#print axioms coreQuotaSum_le_one
#print axioms siteQuotaSum_le
end
end Short2755.Primary.RootGame.Alias29.Reentry
