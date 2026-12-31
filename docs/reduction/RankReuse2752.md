# One retained-sector proof for both rank inputs

At cee444f0a the two retained-sector statements in StepsR6 and StepsR6N
have identical explicit hypotheses and conclusions. They differ in the
section instance. The argument below shares the **narrow** proof, which
requires less of the rank supplier. It is independent of sharing the
grouped lemma in [ProofHeaders](ProofHeaders2752.md).

## Exact bridge

In namespace Uniform2754.ChainDetailed.Product with the opens of
[RankStepNarrow](../../src/Uniform2752FinalPProductRankStepNarrow.lean)
use the statement

```lean
theorem narrow_of_rankStep {e : CellCommon.EdgeBank}
    (wide : RankStepHolds e) : RankStepHoldsNarrow e
```

Fix H with its finite type and decidable equality, u, b and both bounds,
the history s, pools A W L with their inclusion proofs, outR, sw,
sh_bool and the narrow mode proof h. Use
`RankCert.roleModeMatch_toWide h`. At role one this forgets the two
emptiness hypotheses while retaining the cardinality equality. The
other roles keep their conditions. Apply wide at exactly these arguments
and the converted mode. All remaining binders from the population bound
through the two hypotheses on the exit function agree, as do both
sides of the inequality. No comparison of numerical values is needed.
The converse does not follow by this argument. In particular cardinality
one for W alone does not force A empty.

## Application

Replace only the proof of StepsR.retained_sector_step_le and import
StepsR6N in place of StepsR5. Keep its entire wide statement. Take the
wide fact from the instance, apply the bridge at sharedEBank and install
the resulting proof as a local Fact. Invoke
`StepsR.Narrow.retained_sector_step_le` on hk, hq2, hq28, hquota, z,
K, hj, Rp, hvp, hne_j, t_prof, ht_prof, hA, hW, hL, hkm, hm4, hr,
hIH, giving rad explicitly. The returned inequality is the required
one by identity. No instance is exported and no global search rule
changes. StepsR6N imports StepsR5 and RankStepNarrow, neither depending
on StepsR6. The new import is already in the two-root closure.

At this pin the wide source is 55,323 B through the entire proof and
5,248 B up to its first proof delimiter. Allow 2,000 more bytes for
the bridge, application and diagnostics. This targets 48,075 raw B saved
at 0 μG. Do not count a saving if the wide proof is already removed by
pruning. Check both axiom reports and the downstream prefix induction.
