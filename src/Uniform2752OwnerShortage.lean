import Uniform2752Total1DTight
import Alias29Scan
import FreshRetryRows

/-! Statement and proofs; built by the lead before landing.

Which "layer-0 shortage" is which, and the link from the searched tree to `owner_loss`.

**The two objects (read from main).**
* `Uniform2754.Shortage.bill u` (`Uniform2754Shortage.lean`) is `loss 722181 (profile u) + pairs (profile u) / 2 ^ 126`, a sum of join tails `short b m n = pT (Fin (2 ^ b)) m m n` over the PRICED tree of owner width `u`: caps `9667, 2319, 1183, 616, 25, 5` at `u = 16` (also `Uniform2754CallsTree.levels`, `Uniform2754CallsTrace`). It is a definition, not a number: only the upper bounds `bill16 ≤ 39 / 2 ^ 36`, `bill32 ≤ 17 / 2 ^ 36`, `bill64 ≤ 27 / 2 ^ 36` are proved, so `39 / 2 ^ 36` is a bound on `bill 16`, not its value.
* `errF (1 / 2 ^ 126) (tr 4)` (`Alias29PortAll.errF`, `Alias29Shortage.tr`) is the failure bound of the SEARCHED tree: caps `6839, 1965, 1096, 422` (`Alias29Cycles.profiles`), root width `722181`, with `422` leaves; `tr 5`, `tr 6` are the 32 and 64 owner trees. `full_fail` turns it into `pr (¬ Fulln A (tr i) o) ≤ errF κ (tr i)`; `scan_failure` (`Alias29Scan`) says `≤ quant i`, and `quant 4 = shortage 4 = 135 / 2 ^ 36`.

**Answers to the three questions.**
1. `owner_loss` and its wrappers (`OwnerLow.owner_loss_low/_real/_leaf`, `OwnerClash.owner_loss_clash`) take `hs : pr owner ≤ bill u` as a hypothesis; no theorem on main concludes it for a concrete owner event, and nothing on main states `errF ... (tr 4) ≤ bill u`. (`bill_le_loss` only says `bill u + 1 / 2 ^ 80 ≤ loss 0`.)
2. The event `errF (1 / 2 ^ 126) (tr 4)` bounds is `fun o : Orc Node Ans (tr 4) => ¬ Fulln A (tr 4) o` (`scan_failure`, `Alias29Scan`): the scan of the searched tree fails to fill its lists. It is the `owner` of `owner_loss` only if the signer's layer-0 search is the searched tree `tr 4` (not the priced tree of `bill`). The trees differ (bits `6, 9, 9, .., 7` with widths `6839, 1965, 1096, ..` against `7, 9, 9, .., 8` with widths `9667, 2319, 1183, ..`; they share the root width `722181`); the layer-0 mismatch paragraph of `docs/CHECKLIST.md` records that nothing on main relates them or says which the image runs. This module does not decide that.
3. What is proved here is the link for the searched tree with the hypothesis discharged: `owner_loss_scan` (`u = 16`, via `err4_fits`) and `owner_loss_scan_wide` (`u = 32, 64`, via `scan_failure` and `shortage 5 = shortage 6 = 31 / 2 ^ 36 + 32 / 2 ^ 80`): `covers` and the `1 / 2 ^ 80` collision bound give `pr short ≤ loss 0`. The missing statement, named, is that the signer's layer-0 failure is covered by `¬ Fulln A (tr i)` or a collision (that is `covers`, a hypothesis of both theorems; it is exactly the part that identifies the searched tree with the image).

**Joint satisfiability.** `covers` holds for `owner := ¬ Fulln A (tr i)` and `short := owner` with `collision := False`; `pr False = 0 ≤ 1 / 2 ^ 80`; `Scan merkleNodeOf rsd` has instances (`scan_failure` is used with one in `Alias29Miss`). So the hypotheses are jointly satisfiable. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Uniform2752.OwnerShortage
open Finset ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage Alias29.SearchCost
open Uniform2753.CountScreen.Rates (loss)

/-- The searched tree at 16 owners fails with probability at most `errF (1 / 2 ^ 126) (tr 4)`. -/
theorem scan_failure_errF (A : Scan merkleNodeOf rsd) :
    pr (fun o : Orc Node Ans (tr 4) => ¬ Fulln A (tr 4) o) ≤ errF (1 / 2 ^ 126) (tr 4) :=
  full_fail A _ share_merkle _ (wf 4 (by norm_num)) (bal 4 (by norm_num))

/-- `owner_loss` for the searched tree at 16 owners, with its shortage hypothesis discharged. -/
theorem owner_loss_scan (A : Scan merkleNodeOf rsd) (short collision : Orc Node Ans (tr 4) → Prop)
    (covers : ∀ ω, short ω → ¬ Fulln A (tr 4) ω ∨ collision ω)
    (hc : pr collision ≤ 1 / 2 ^ 80) : pr short ≤ (loss 0 : ℝ) :=
  (pr_mono covers).trans ((pr_or _ _).trans
    ((add_le_add (scan_failure_errF A) hc).trans err4_fits))

/-- The same at 32 and 64 owners, through the old certified bound `shortage i`. -/
theorem owner_loss_scan_wide (A : Scan merkleNodeOf rsd) (i : ℕ) (hi : i = 5 ∨ i = 6)
    (short collision : Orc Node Ans (tr i) → Prop)
    (covers : ∀ ω, short ω → ¬ Fulln A (tr i) ω ∨ collision ω)
    (hc : pr collision ≤ 1 / 2 ^ 80) : pr short ≤ (loss 0 : ℝ) := by
  have h1 := scan_failure A i (by omega)
  have hq : (quant i : ℝ) + 1 / 2 ^ 80 ≤ ((Uniform2752.Bridge.loss 0 : ℚ) : ℝ) := by
    have e : Uniform2752.Bridge.loss 0 = 39 / 2 ^ 36 + 1 / 2 ^ 80 := rfl
    rcases hi with rfl | rfl <;> norm_num [quant, shortage, e]
  exact (pr_mono covers).trans ((pr_or _ _).trans ((add_le_add h1 hc).trans hq))

#print axioms scan_failure_errF
#print axioms owner_loss_scan
#print axioms owner_loss_scan_wide
end Uniform2752.OwnerShortage
