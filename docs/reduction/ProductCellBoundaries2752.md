# FinalP cell and rank proof boundaries

## Approach

Use a single theorem to produce both properties of one product-cell
block. Keep the range checks independent so the kernel can finish each
one before moving to the next. The producer of a narrow rank instance is a
separate target. Changing it alone cannot replace the whole proof from that
instance to security.

Run `python3 tools/replay_notes.py product_cell_boundaries`. The replay
[product_cell_boundaries.py](scripts/product_cell_boundaries.py) reads
Git commit 27a27266fd559fc0e69faf16868556efc6853f16. It uses the import
parser from tools/build.py with roots Uniform2752CertificateReduced and
Images2752. It measures the change in reachable local sources when omitting
the named modules. Missing tables and external libraries are outside this
inventory. It also checks the coverage and widths of the generated range
checks. It does not verify their Lean proofs.

## Measured ceilings

Raw bytes are sums of Git blob lengths. R4 bytes are sums of the output
files after declaration shaking by packer 17953096b66545ace60eec520c5f2be8699db627
for certificate_reduced and the three Images2752 roots images2752,
images2752_signature and images2752_bytes. The replay recomputes the raw
column. Neither column is an incremental packed delta.

| Omitted provider | Raw bytes | R4 bytes |
| --- | ---: | ---: |
| Reachable ProductCell step modules | 1,199,397 | 1,182,166 |
| RankCertK slice producers imported by ProductRankPaid | 290,730 | 283,666 |
| ProductRankPaid including the rank instance | 426,681 | 419,142 |
| FinalPProductRankSlicesAll including both branches | 1,948,354 | 1,826,055 |

The three rank cuts are nested. The step cut is disjoint from all three.
SecurityClose uses Narrow.security_images2752_rankStep, which consumes a
Fact supplied by ProductRankPaid. Keeping that consumer keeps the narrow
security argument through SecurityInputsNarrow. The last row requires
replacing the argument as well as the instance. Retaining the bridge
rankStepHoldsNarrow_of_slices restricts the opportunity further to the
slice producers in the second row.

## Cell contract

Measured by the replay, 33 data modules contribute 297 incoming imports
to 312 step modules. The 279 blocks have 544 navigation groups. Width 16
uses all eleven blocks for q from 9 through 27. Width 32 uses blocks zero
through four for q from 12 through 25. Its other blocks use the width-16
proofs by radius and quota congruence. Keep those imports and the guard
bank at stage eleven.

Use the following cases, counted from the generated proof headers.

| Case | Blocks | Contract chunks per block | Step chunks per block |
| --- | ---: | ---: | ---: |
| Ordinary | 232 | 8 | 4 |
| Stage three, q equal to 9 or 10 | 2 | 16 | 4 |
| Other stage three | 31 | 32 | 4 |
| Stage four, width 32 | 14 | 0 | 4 |

Each chunk checks eight consecutive navigation entries. The replay
checks the offsets, depth, bank and expected function for every group.
The 2,880 contract chunks and 1,116 step chunks total 3,996. Preserve the
four separate stage-three ranges before joining. Width 32 at stage four
reuses the width-16 contract through buildContractBank_congr_j4 and
retains the metadata equality. It still needs its own step bank proof.

The proposed constructor consumes the cap equality, checkRankInv,
well-formedness of the next bank, contract metadata, absence of the
sentinel in the current bank, and both bank equalities. Obtain each
bank equality by joining the ranges with navEqRange_join4 or
navEqRange_join8 and applying eq_build_of_navEqRange with the length
equality n = 2^k and the canonTop check at depth k. For the contract also transport by buildContractBankFast_eq.
Apply checkedStepBank_wf_and_step once. Project the two conclusions for
wf_ok_all and step_ok_all. Keep the cross-width contract equality and
metadata available to stage four. No new scalar-root or rank premise can
be charged as a saving.

## Estimate

The price target is zero additional μG with unchanged banks and outputs.
The RT-14 conversion factor 47,633,289 / 59,442,634 gives an estimated
0.947 MB gross for the step row. A scenario with 40,000 packed bytes
for common proofs, 950 per block and 35 per leaf costs an estimated
444,910 bytes, leaving about 0.50 MB. This requires replacing the full
per-block boilerplate as well as the joins. The leaf allowance assumes
short proof arguments with types supplied by the enclosing theorem.
If declarations must stay separate, that estimate may fail.

Keep the number and width of kernel reductions fixed. Combining all
leaves in one decision can raise peak memory. A pilot should compare
the two stage-three sizes and a shared stage-four pair against the
existing split, including the largest declaration, time and memory.
Actual packed savings, elaboration and resource limits are open.
