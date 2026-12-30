import SignLogHeapRootAllowance2752
import SignLogHeapBudget2752

/-!
Booking of the root-child match in the search budget (cost plan H9, gap (c) of the H7c audit).

`MatchAt.run_root` (`SignLogHeapRuleChildRun2752`) bounds one successful match at a root child by
`10 b + 59` steps, `b` the length of the reply's label bucket (`b < 256`). That bound replaces
`7 n + 55` for root children.

* `root_match_paid`: the drop of the root allowance `D` on the append (`allowD_appended`,
  `5 + 10 b`) pays all of it but `54` steps: `k + D' ≤ D + 54`.
* `root_fixed_le`: those `54` steps fit the fixed share `55` that the nonroot match already takes
  from the per-reservation body allowance (`7 n + 55` with `T` paying `7 n`). So the booking adds no
  step to `fixedCost` and nothing to `320 A + 40`.
* `terminal_miss_fits`: the helper's miss exit at a root child (`MatchAt.run_miss`,
  `SignLogHeapRuleChildMiss2752`, at most `2627` steps with the pair call) fits the terminal
  allowance in place of the `2568` of `terminal_fits`.

Hypotheses of `root_match_paid` are those of `allowD_appended` and the step bound. They hold together
for every successful root-child match (`run_root` needs `b < 256`, the label is below 128, a match
needs a free slot).
-/

namespace Alias29.U2752.LogHeap.Logical
open Signer.Scan.Attached (Layer)
set_option autoImplicit false

variable {l : Layer} {H : Heap} {li ri : ℕ} {v : BitVec 256}

theorem root_match_paid (one : H.active = 2 ∨ H.active = 3)
    (room : H.top.recs.length < capacity l H.active) (lab : H.label l v < 128)
    (r256 : bucketLen H H.active (H.label l v) < 256) {k : ℕ}
    (hk : k ≤ 10 * bucketLen H H.active (H.label l v) + 59) :
    k + allowD l (H.appended l li ri v) ≤ allowD l H + 54 := by
  have := allowD_appended (li := li) (ri := ri) one room lab r256
  omega

theorem root_fixed_le : 54 ≤ 55 := by decide

theorem terminal_miss_fits : 12 * 320 + 2627 + 1000 ≤ 300000 := by decide

#print axioms terminal_miss_fits

end Alias29.U2752.LogHeap.Logical
