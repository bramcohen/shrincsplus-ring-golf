# Fuel and slots for the exact retry table

[RetryH.H](../src/Uniform2752RetryH.lean) bounds exhaustion after a
prefix-weighted estimate of the skip and retry probabilities. The table
takes the skip cap `s` and retry cap `r`. Here the non-skip floor is
`1 − s`, so a retry counts as a non-skip.

## Thresholds for 2⁻³⁹⁵

[RetryWindowRates](../src/RetryWindowRates.lean) checks the following
thresholds at the stated weights. Fuel is measured in multiples of
131,072 attempts. On that grid the table is at most 2⁻³⁹⁵ exactly when
both minima in the row are met.

| Non-skip floor | Retry cap | Minimum attempts on grid | Minimum slots |
|---|---|---:|---:|
| 1/120000 | 10⁻¹⁰ | 32,899,072 | 25 |
| 1/81920 | 10⁻¹⁰ | 22,544,384 | 24 |
| 1/81920 | 26/10¹² | 22,544,384 | 21 |
| 1/81920 | 27/10¹² | 22,544,384 | 22 |

The first row uses the weights of `RetryH.tail`. At 2²⁵ attempts the
26-slot choice there has one spare slot for this table bound. The second
row changes just the non-skip floor. The last two test the sensitivity
to the retry cap near the averaged rates reported in §3.2.

A smaller skip or retry weight can only decrease the result. More fuel
also suffices between grid points. These tests give no lower bound on
a particular signer's failure probability. The actual signer needs the
averaged estimates after every relevant history, with the earlier reads
held fixed. A fixed outside table need not satisfy the caps.

## Calculation

[RetryWindowBounds](../src/RetryWindowBounds.lean) uses the recurrence
directly. For nonnegative weights with `s + r ≤ 1` and `s < 1`, put
`q = s + r` and `d = r / (1 − s)`. At fuel `n` and slot count `k`,

```text
max(qⁿ, dᵏ) ≤ H s r n k ≤ qⁿ + dᵏ.
```

The two lower bounds follow separately by induction. The sum uses
`s·d + r = d`. Outward rounding of rational powers at 128, 4,096 and
131,072 attempts keeps the final comparisons small. Each lower bound
rules out the preceding grid value or slot. The sum clears the target
at the two minima together.

## Cycles

[RetryWindowCycles](../src/RetryWindowCycles.lean) checks the public
[uncapped reference plan](../src/SignLoopTermination.lean). With the
exit reserve included in the one-time allowance it costs

```text
168,623,328 + 250·n + 1,958,103,205·min(n, k).
```

At 2²⁵ attempts the strict cycle limit of 2³⁶ permits through 30 slots.
The first row therefore allows 25–30 slots and the third allows 21–30
under the two numerical tests. This calculation leaves the candidate
instruction paths and costs to be checked.
