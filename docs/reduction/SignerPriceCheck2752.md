# Charging every old-prefix exception at 2,752 bytes

The extra success surcharge can be paid on **all four stages**. The
calculation gives V₀ ≤ 20323.937922 and a signing moment ≤ 65517.501596
for the 15-payment signer under the execution and sampling premises
below. It removes the need to price a successful HT1 or HT2 path on
an exceptional old tape at its ordinary success rate. This calculation
also uses a tighter rational upper bound for the exponential rate, so
its final number cannot be used to measure the surcharge in isolation.

Run `python3 -I -B docs/reduction/scripts/SignerPriceCheck2752.py`.
The two inputs are Uniform2752StrictSheet.lean and Uniform2752ScreenCensus.lean
at main `9b5586cc3`. The rate check and all products use rational
arithmetic. This note supplements SignerCensusEstimates2752.

## Overflow at two visits

Fix an installed indexed child in each of two visits. The lists need
not occupy equal physical addresses. In each visit suppose the entry
layout, code, current slot, chain and parent invariants of
SignLogHeadAppendExact2752.indexed_exact at `7861ba0a8` hold.
SignLogHeadClear2752.clear writes 64 doublewords to each child,
zeroing all 128 heads in each. This removes any dependence on the
previous contents, including a full chain from an earlier visit.
The upper and owner callers are SignLogHeadInstall2752.install and
SignLogOwnerHeads2752.Inventory.clear_heads.

For matching ordered record sequences, induct on the number already
inserted. Empty lists match. At each step, compare the two chains for
the input residue using the stored **values**, so relocation is harmless.
By SignLogHeadChain2752.Accept, the test is length below 256 and a
different two-limb value at every occupied position. These two
predicates agree separately. On acceptance, Outcome.saved and
Directory.insert append the new record to the end, preserving order
and leaving all other buckets fixed. At the first duplicate, or when
the chain already contains 256 elements, Accept is false. In particular
for an attempted 257th distinct record the length comparison alone is
false. Apply Outcome.miss in SignLogHeadAppend2752 to the outcome
from indexed_exact. The PC is the saved link plus 624 with the low
bit cleared, the memory is unchanged and the check takes at most
2567 ordinary steps with no HASH. This holds independently at each
visit. A traversal of the other child sees the old matching subsequence
in emission order until this stop. Matching input sequences for a
particular pair of visits must still be derived from the selected
address, fresh installation and the caller invariants. For the cost
bound we need only the success flags and incoming carries on the
shared stages, plus a hard charge on each occurrence.

## Owner bound at a fixed prefix

For a fixed paid visit assume the menu rules of FSOwnerCount2752 §2
and LogCapOwnerMeter2752 at `df3dfa691`. Each owner has at most 2k
half keys and 20 quarter keys. A completed fill marks its own key
valid even for a zero answer. The flag and links survive later fills,
pair writes, suspensions and returns until this visit ends. A hit
performs no chain. If a chain is interrupted, charge its partial work
to that key and stop. Under these rules assign each chain to the
first miss of its key. The assignment is injective and charges at most
eight blocks per key. This includes both quarter fills demanded by
a half miss and avoids counting them again as half work. Repeated
requests for a live key need no freshness assumption. The count starts
over on each new visit.

On the capped signer, first full is terminal for the local tree.
At each nonroot frame charge a tip root hash or a pair hash to its
slot before advancing END. On an immediate twin or index miss charge
the pending slot once, then stop. On a deeper veto the produced slot
is retained. A resumed partner scan changes the cursor and does not
reproduce an already credited slot. These are the single-production
rules of LogCapOwnerMeter2752. Under those rules no path needs a
second-list term. For capacities c at depths d = 1 through H, there
are Σ 2^d c_d slots. Use SignLogCapChildReserve2752.table4 through
table6. The offer debit decreases before the callback, giving at
most 1150000 paid answers. The only other charges in the following
count are the fixed ring cost, the 96 reserve and one optional call.

| Width | k | Slots | Chain blocks | Fixed | Total bound | Room below width price + 1250000 |
|---|---:|---:|---:|---:|---:|---:|
| 16 | 25 | 54916 | 8960 | 780143 | 1994116 | 67256 |
| 32 | 17 | 56420 | 13824 | 793974 | 2014315 | 64368 |
| 64 | 15 | 63620 | 25600 | 807293 | 2046610 | 56252 |

The bound is pointwise under the stated invariants and is therefore
unchanged on every positive-mass history satisfying them. It does
not prove the invariants from the installed entry. In particular the
fixed per-tip allowance of 49 blocks in the termination proof cannot
replace the one-fill-per-key property here.

## First-list coupling and the price of success

Fix a history fibre and a current address with unexposed search cells.
The sampling premise is the assignment in FSOwnerCoupling2752 §§2–3
or the upper-row counterpart in Uniform2754WorkerThreeLocalRows.
It requires a nonanticipating assignment of distinct fresh physical
coordinates to distinct tape coordinates until the first defect.
Use the identity of ordered operands and the carried target to assign
each callback. Hits to saved cells do not allocate new coordinates.
On this premise the product comparison survives an earlier stop.
Record only the assigned pairs up to that stop including any deciding
read. Swap the physical and spare words at recorded pairs. The
inverse replays the deterministic algorithm using the output tape,
recovering the next pair from the previous replies before reading
its value. It stops at exactly the same time, including an overflow
detected from the last recorded reply. Undoing those exchanges
recovers both inputs. Hence the completed tape is uniform, including
uninspected suffixes. This argument needs no conditioning on eventual
success or on a full bucket being absent.

For the old prefix use the first old capacity at **each** site of
the extended tape. On a nonshort old tree, each demand through the
old root limit is served by this prefix. Induct from the tips upwards.
A parent asking for its next child sees the same prefix of that child
by the induction hypothesis. A newly received child scans the other
side in order through the matching bucket. By the preceding directory
argument this is exactly the old matching subsequence until an early
exit. Suspension preserves the opposite list and the next index.
A first-full stop before the old demand would imply an unavailable
child on the old nonshort tree. Exclude the separately charged twin
and overflow events. Thus the old comparison pays every successful
prefix up to the old limit, with the same offer words. On success the
number of calls in the capped prefix is bounded by the corresponding
old prefix charge provided the new bookkeeping uses no HASH. This
last requirement concerns the changed instructions only.

Let R = 2^(16/3744996). At stage i let Bᵢ be 2 raised to minus
19, 23, 28 or 34, respectively. The old bad mass is at most

    Lᵢ + δᵢ + (1−xᵢ)^Oᵢ + qᵢ^14 < Bᵢ.

Here L covers old shortages and repeated operands, δ is the two-child
overflow bound, O is the old offer count, x is the issue probability
and q is the upper refusal fraction on a match. These inputs follow
the conventions of Uniform2754WorkerThreeLogTail2752 §2 and
Uniform2754WorkerThreeLogCap2752 §4. For the overflow term, a cell
hits a fixed bucket with probability at most 1/m + 2⁻¹²⁰. On the
independent auxiliary arrays the expectation of 2 to the power of
the bucket size is bounded by (1+1/m+2⁻¹²⁰)^c. Use threshold 257
and union over both children and m buckets. Counting defects before
conditioning avoids assuming independent residues on good histories.

On the good set use the strict old success estimate for the actual
fixed inputs and incoming carry. Off that set use the hard bound Dᵢ
even on a success. For success indicator S and actual stage charge C,

    E[R^C S] ≤ priceᵢ Srᵢ + Dᵢ Bᵢ.

This follows by splitting the expectation, using the nonnegative
old successful-work majorant on the whole auxiliary tape for the
first term, and the pointwise hard bound times the bad mass for the
second. A later success after O unsuccessful offers is included in
the second term. No pointwise comparison on a defective tape is used.
The actual old successful-work comparison and its strict rate remain
premises, separately for each width and upper stage.

For failure at the two extended stages use L + δ + q^14 + (1−x)^N
plus B/8192. On an extended shortage outside the already charged
old defects the first O draws must miss, unless the refusal stop
already charged occurred. The shortage is determined by the nondraw
arrays before drawing offers. The enlarged join bound 1/8192 from
FSOwnerRedesign2752 and the old miss bound B therefore multiply.
For the two unchanged stages use B + q^14 as a conservative bound.
Multiply each failure bound by Dᵢ. This proof requires the captured
history to retain the product law on the remaining blocks. A global
tail estimate alone cannot be used at this step.

## Applying the scalar check

Use u = 1 + 29613841/10^13. The script checks (1/u)^3744996
strictly below 1/65536 by repeated squaring with upward rounding,
so u ≥ R. Powers are bounded directly at u. The strict old-price
premise here is stated at the **block exponents**, before any
rounding to tabulated z factors. For owner use the three width
prices, apply the inequalities at fixed width, and average the
nonnegative majorant over the unfiltered digest law. Its dependence
on the width factor is affine with nonnegative coefficients.
Uniform2752DigestStep.width_law supplies the weights at each mark.
For shared strata use the maximum width factor, bounded by 6/5 of
the mean. The explicit hard allowances for HT0, HT1 and HT2 are
1870411, 2210765 and 2100739 blocks. The three corresponding reserve
rows fit individually, including HT2 launch.

Use the success and failure coefficients in the physical order
recurrence in SignerCensusEstimates2752. The extra Dᵢ Bᵢ term now
applies even at HT1 and HT2. For each j from 14 down to 0 the
denominator is positive. With all products evaluated at upper bounds,
rounding the quotient upward to a millionth proves the required
one-step inequality by multiplication by that denominator. All
gain factors are products or sums of nonnegative numbers. The
script checks all fifteen inequalities and V₀ ≤ 20324. The initial
factor u^395261 combines the transferred tree price and seed. The
mean over the actual sample follows only once the stated machine
and history premises are established. No clean integrated run or
independent paper review is claimed.
