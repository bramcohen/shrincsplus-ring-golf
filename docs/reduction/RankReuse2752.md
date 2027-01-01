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

## Sharing the backward induction

At efcbe30b5 the earlier bridge and [grouped proof](ProofHeaders2752.md)
are submitted for checking. The R6 source fell from 55,323 to 5,647 B.
With the changed R7 and R8N files and the 51,032 B R7N no longer
reachable, the raw two-root reduction is 100,596 B. This is a graph
comparison, with the unused file still present on the branch.

The next two statements have the following exact specifications.
Keep the theorem headers of `StepsR.prefix_tree_bound` and
`StepsR.CstPhysV2_congr_supported` at cee444f0a, including their
wide section instance. The Narrow counterparts have the same explicit
headers with the narrow instance. Move the two Narrow declarations
from R8N into a closed Narrow section in R8 before declaring the wide
instance. This is possible because R7 imports R6 which imports R6N,
and the grouped bound no longer needs the wide instance. In particular
the retained call in the induction resolves in Narrow while the
grouped bound resolves in StepsR. Neither proof needs a later result
of R8. All remaining R8N declarations import these names via R8.

For each wide statement let the local narrow instance be the bridge
of its wide fact. For the first, apply the narrow theorem to hk, hq2,
hq28, hlow, hcell, hquota, z, hK1, hr, j and hj11. This leaves a
universal quantifier over exactly the same prefix and its validity
proof, with identical suffixScoreAtV2 sum and identical prefixApply
bound. For the second, apply narrow congruence to k, hOe₁, hpay and
hitems, leaving precisely the same quantifiers over supported states
and lanes. Neither step reorders the sum or changes a bound. Since the
wide instance is introduced only after closing the Narrow section, it
cannot enter the narrow induction through implicit instance inclusion.

Estimate 16,000 raw B saved from the two repeated proof bodies after
allowing for wrappers. This is within the repeat screen of ProofBudget.
Check both kinds of instance separately and inspect axiom reports for
both declarations in both namespaces.

## Import replay

At 669eb88f6 the joint trial removes 66,127 raw bytes from the four
edited modules and leaves only R7N outside the earlier closure.
The [two-root inventory](SPorts2752.md) moves from 8,695 modules at
53,042,366 B to 8,694 at 52,925,207 B. The 117,159 B difference
includes the earlier 100,596 B. The absolute gap is still large.
These are source measurements before pruning. The new Lean proofs
are queued and no build credit is taken.

Run `python3 -I -B docs/reduction/scripts/RankReuse2752.py DIR` with
graph.tsv and sizes.tsv from the ResidualMix snapshot. For suffixes
6, 7, 8 and 8N, place the trial's Uniform2752FinalPProductStepsR
file under rank in DIR, named by suffix alone with extension .lean.
The comparison substitutes the four measured file lengths and their
import lists, then traverses both security roots.
