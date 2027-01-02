# Sizing the first 100 bands at width 16, load 21

The ordered selection from InteriorCheap.selected contains 241 bands
for this pair. Run python3 -I -B docs/reduction/scripts/JointLedgerPilot2752.py
from the checkout. The SHA256 covers stdout. This is an instrumented
**Python** replay. The Lean kernel benchmark in InteriorJointClosure
§4.3 remains unmeasured.

Use the first 100 in generator order, the original Fold.matrix,
the strict terminal counts as in JointExactFour, and the full
nonsimple grid including interior samples. All individual outputs
fit the stored bounds. Summing just these 100 gives

    actual    2401279503988841259582156406035327006037077933883315
    reference 2727313974646929528420743301884961622504747510955238

This is a partial sum, not a book test. The run took 14.82 user
CPU seconds, 18.85 elapsed and 513409024 B peak resident, including
instrumentation retaining all distinct rows. No projection to Lean
seconds or GiB follows from those numbers.

| Computation | Count |
|---|---:|
| Matrix invocations | 14465 |
| Distinct generator argument tuples across sample | 11615 |
| Sum of distinct tuple counts within bands | 11886 |
| Distinct prefixes of MatIn keys before core and tail | 8546 |
| Source rows across distinct generator tuples | 59161 |
| Distinct row values | 48864 |
| Nonempty entries across distinct generator tuples | 268488 |
| Advances including carried codes | 20027 |
| Entry visits in advances | 476240 |

## Cache choice

For the generator tuples, resetting a cache on every band costs
271 more misses than global sharing. This keeps 2579 of 2850
possible reuses. For the actual Memo.get keys the prefix alone
includes both limits, top-book bit, site vector, slots, relative
position, last bit and free mask. Different prefixes force different
keys, while identical complete generator tuples imply identical keys
for a deterministic construction. Thus for one unbounded association
list starting empty on these calls, the first occurrences alone
require at least choose(8546,2) = 36512785 key comparisons. The
bound counts visited pairs, not cost per equality. It assumes
materializing one matrix per reference invocation and retaining
each miss in the same list.

With per-band reset and the observed call order a lookup scans at
most the number of previous distinct generator tuples in its band.
Summing that count gives at most 1001829 comparisons. Caching
the 11615 distinct generator results naïvely, without sharing rows,
would retain 78292163 B of natural-number payload even before list
or object overhead, using whole bytes for each positive field.
Avoid a shard-wide matrix association list. Reset per band or
stream per block. Correctness of a reset follows from validity
of the empty cache and the result projection of matrixMemo_spec,
by induction on the remaining calls. No numerical result changes.

Treat upstream tables separately. In the reference implementation
core had 8984 hits and 2634 misses, tail had 11501 hits and 117
misses, and masks had 11923 hits and 13 misses. These are counts
under the generator's actual cache policies, not guarantees for
Memo.get. The best target for persistent sharing in this sample
is the small set of mask and tail keys.
