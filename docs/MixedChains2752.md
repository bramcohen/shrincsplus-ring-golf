# Ordinary and absorbing chain costs at 2,752 bytes

The four decoded words have 50 ordinary digits and 36 absorbing digits.
Only the latter need pair selection. Let `R` be the sum of these last
nine digits across all four layers.

## How many selections can occur?

[MixedChainRounds](../src/MixedChainRounds.lean) proves a sharp bound for
each screen. The verifier bound holds even before checking coverage.

| Layer | Target | Maximum R in this layer | With at most two zero starts |
| --- | ---: | ---: | ---: |
| HT0 | 435 | 435 | 435 |
| HT1 | 396 | 378 | 371 |
| HT2 | 434 | 434 | 434 |
| HT3 | 397 | 378 | 371 |
| Total | 1,662 | 1,625 | 1,611 |

A digit of width `w` contributes at most `w - 1`. That last value
starts the chain at zero. The strict rule allows at most two such
digits in a word, so the last nine sum to at most `9 * (w - 2) + 2`.
Both bounds are also capped at the full target sum.

The theorem `sharp` gives in-range ranks attaining the four maxima
together. The wide witnesses cover every required pair. On HT1 and HT3,
nine 42s work for coverage. For the strict test, change seven to 41 and
add seven to the first ordinary digit. The first HT3 digit stays below
its own maximum of 41. These are witnesses in the rank space. Reaching
them in the same execution is a separate question.

## What remains for the caller?

[MixedChainCost](../src/MixedChainCost.lean) uses the
[chain charge formula](../src/VerificationChainSteps.lean). Count 17
ordinary setup cycles and five exit cycles per ordinary digit, one
terminal test per absorbing digit, 21 ordinary cycles per round and
`k` extra cycles per absorbing round, including its loop branch.
With 1,662 rounds the total is

```
50 * 22 + 36 + 1662 * 21 + k * R = 36038 + k * R.
```

For the five-cycle selector, the verifier maximum is 44,163. Using the
strict maximum of 44,093 would miss 70 cycles. At 2,257 blocks this
leaves 212,827 of the 256,990 ordinary cycles for everything else.
The earlier 37,138 figure in [VerificationChainCounts](../src/VerificationChainCounts.lean)
assumes the same 26 fixed cycles and 21 per round for every chain.

As a conditional comparison, a two-cycle selector with two additional
setup instructions per absorbing digit gives 39,360 including that
setup. It saves 4,803 ordinary cycles at the maximum. The arithmetic
alone does not establish such an instruction path.

[MixedChainBudget](../src/MixedChainBudget.lean) keeps the ring, root,
leaf, path and final stage costs and any excess above the individual
chain allowances. Its `obligations` lemma also charges the digest. Use
it at each verifier input with a digest segment and a
[tail](../src/VerificationStages.lean) for every continuing state. The
allowance still has to cover decoding, pair templates, loop setup,
data movement and all other caller work. The actual image paths and
their costs remain open.
