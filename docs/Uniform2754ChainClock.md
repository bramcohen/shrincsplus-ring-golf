# One tick for the missing top pair

This is an accounting change to [AllBudgets](Uniform2754ChainAllBudgets.md). Use it when an absent top pair must be discarded separately. [Eager21](../src/Uniform2754FinalEager21.lean) already uses the 2⁻¹³² allowance for excess work. That event need not contain a missing pair. No part of that allowance is reused here.

## The physical horizon

Write Q for the actual winning budget. By [blades, leaves_paid and root_exact](../src/Uniform2754ImagesKeptConstruction.lean), root calls are at least 412 × 926 = 381512. The remaining pending count and search length are natural numbers. [upperKey_cost](Uniform2754ImagesKeptUpperKey.lean) adds three. Only the weaker bound K ≥ 4 is needed. This requires the actual service keygen field to be upperKey. The argument includes the case in which the retained search fails.

* For Q ≤ 3 [compile_eq](../src/Uniform2754TransportBottomDriverExact.lean) excludes every win. For Q ≥ 2¹²⁷ the unit bound suffices.
* Otherwise take B = Q−1 and q = B−2 = Q−3. The physical experiment still tests Q. Apply [underAverage](../src/Uniform2754FinalAveraged.lean) to the **numerical comparison** at B, with 3 ≤ B and q ≤ 2¹²⁷. Its actual argument is an arbitrary nonnegative extended real. No monotonicity from a larger physical budget to a smaller one is presumed.
* In [under_exact](../src/Uniform2754TransportBottomDriverUnderExact.lean) use q for the cap together with LIFETIME. The replay length estimate and K ≥ 4 give at most Q−4 signs on a winning path. Thus restrict_eval applies and the same winning execution is preserved. Apply compile_eq and count_steps to that capped execution at Q. Each sign costs at least one. Its public trace including verification has length ≤ Q−4. [walk_done](../src/Uniform2754TransportBottomDriverTerminal.lean) needs only length ≤ q. There is even one spare entry.
* Build all reader experiments, lists, masks, discrepancy terms, leave and retry terms at this same q. All per-action allowances must use q, including any union over a public clock. A term counting all internal reads cannot be reduced by declaring those reads public actions. Keep the eager work event at the original Q.

## Numerical comparison

Let a = 2⁻¹³², b = 1 + 2⁻⁸⁰ ([biasFactor](Alias29Slim.lean)), and R be the expected amount counting only retained successes with a top pair. Suppose the physical placement gives an unconditional missing-pair probability m ≤ a under the comparison law. Keep the full key law. Set the winning reward to zero on missing pairs, and retain their weight in the original denominator. The failure-vector law must apply on that whole space, with a defined completion there. Conditioning all keys on success would require a different proof.

The eager inequality and this disjoint split give actual ≤ a + b(R+m). Apply underAverage at B to the number a + bR with its top premise by reflexivity, using the retained comparison and its other hypotheses. Then

    actual ≤ (Q−1) 2⁻¹²⁷ + b 2⁻¹³² ≤ Q 2⁻¹²⁷.

The last inequality only needs b ≤ 32. If the missing-pair charge is obtained directly on the physical law the factor b on that charge is unnecessary. Any proof using keys outside the guarded support must show that the missing-pair event priced here contains those discarded outcomes.

This leaves the pooled price unchanged. Open inputs are the concrete placement, completion of flags, exact program agreement and retained comparison at q. This is a paper reduction. None of the existing Lean theorems has changed.
