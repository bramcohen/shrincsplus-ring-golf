# Average the appended ticket in the Heavy padding argument

This is a paper refinement of the seven-load padding estimate in [#658](https://github.com/bramcohen/shrincsplus-ring-golf/pull/658) and the Sweep extension in [#643](https://github.com/bramcohen/shrincsplus-ring-golf/pull/643). The outer Heavy cap and installed images are the same. The proposed use is to reduce kernel checks. The staged S1b codec already covers the old size opportunity in the seven omitted loads. [Overlap account](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8296310482)

## Survival under independent extension

Fix the old helpers, the target, and a date `j` for which `deepAt` holds. Choose a child `y` of the target sibling with no old Immediate witness. Appending a helper preserves the old positive Direct and Immediate witnesses, the Valid disjunctions and Guard. For the Joined case use witness inclusion through `joined_mono`.

Write `u` for `Event.width k`. The first two route fields of a uniform appended ticket are uniform on `Fin 64 × Fin (2^46)`, independently of the rank field. The owner reduced modulo `u` is uniform since `u` divides 64. The low `j+1` turn bits, read in recurrence order, represent a uniform element of `Fin (2^(j+1))`. Thus the appended position at date `j+1` is the residue modulo 2049 of a uniform integer on `0, …, N−1`, where `N = u · 2^(j+1)`. Using the opposite last turn permutes those integers.

Three conditions suffice to preserve the two negative tests at date `j`.

1. Exclude arrival at the sibling with the chosen turn to preserve the negative Visited test.
2. Exclude arrival at the sibling with the opposite turn to preserve the negative GoodSend test, independently of the rank.
3. The sibling is one of the two possible parents of `y`. Its exclusion in the first test leaves one other site to exclude for the chosen-turn arrival. This preserves the missing Immediate child.

Each condition excludes at most `ceil(N/2049)` integers, since it fixes one residue class in one of the two uniform position laws. Consequently the probability of losing `deepAt` upon extension is at most `3·ceil(N/2049)/N`. For `N < 2048` the ceiling is one and `N ≥ 2u`. For `N ≥ 2048`, `N` is divisible by 2048 and the ceiling is at most `N/2048`. The uniform failure upper bound is therefore `3/(2u)` over dates 0 to 25 and `3/2048` over dates 26 to 35. The latter range always has `N ≥ 2048`.

Averaging first over the appended ticket and then the old bucket and target gives a lower survival comparison from a smaller load to a larger one. Iteration gives the inverse survival factor `(1−δ)^−(r−q)` when using a checked load `r` to bound load `q`. This uses an explicit product decomposition of `Bucket (q+1)`. The finite residue count, the averaging lemma and the restricted dispatch are Lean gaps.

## Integer estimate

The replay `docs/reduction/scripts/heavy_averaged_padding_2752.py` reads the three existing Lean banks for the pooled weights, the first and middle caps, and the Sweep caps. Its figures are measured by exact rational arithmetic and integer rounding. They estimate the proposed checker workload and internal price, with zero target increase in the public bound.

The seven omitted loads are 33, 35, 37, 39, 41, 43 and 44. Use the next retained load as the endpoint in each early and middle price. The rerating ratio is the pooled weight ratio times the inverse survival factor. First obtain unrestricted prices at those endpoints using the early and middle spill comparisons. The measured 123,762,749 ticks of headroom use the existing 520,025,277-tick deep upper bound and the fixed pooled cap `109·4002/4379` under the 713.58 total.

| Model | Extra ticks | Remaining ticks |
| --- | ---: | ---: |
| Four exclusions per owner width and per-row spill | 120,041,096 | 3,721,653 |
| Averaged survival and per-row spill | 96,794,206 | 26,968,543 |
| Averaged survival and one grouped spill | 94,794,457 | 28,968,292 |

For the grouped spill, sum the copied coefficients by width and retained endpoint. Multiply the largest coefficient sum by the existing 21,242-tick global spill bound. All the original spill terms are nonnegative, so this bounds their entire copied contribution once. The existing total already charges the original spill.

For Sweep, retain the last live load in each width. Its comparison first bounds the union by the regular event, then extends that regular event by arbitrary helpers. This uses the same positive-witness inclusion and requires no survival factor. A skipped load `q` charged at (r) contributes the rounded pooled-weight ratio times the existing `sweepTicks` at (r). Adjacent exact comparisons confirm that `sweepTicks` divided by pooled weight is nondecreasing in each width. The next retained load therefore minimizes the copied charge for a given schedule.

With the per-row Middle spill allowance, the common schedule 46, 50, 56, 62, 68, 72 and 73 costs 24,642,301 additional ticks and retains 18 of 78 width/load checks. A width-specific schedule can retain 14 checks at 17,156,551 additional ticks. The cheapest 13-check width-specific schedule costs 27,643,354 ticks and requires the grouped spill allowance. These results use exact dynamic programming over contiguous intervals. The existing eight Final dates are held fixed.

The replay checks these prices only. The regular-event transport, extension and dispatch still have to be proved in Lean, and actual kernel time and peak memory require a paired build.
