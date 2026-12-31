# Four edits against the same residual plan

These disjoint source changes start at the [ResidualMix](ResidualMix2752.md)
scenario. Charge the full replacement files for the three data edits,
including new shared modules. Scale each surviving core rank file by
its original allocated cost divided by original bytes, rounded down.
Exclude R7N by the [import replay](RankReuse2752.md).

| Trial | Raw before | Raw after | Allocated before | Repriced | Saving | Remaining gap |
|---|---:|---:|---:|---:|---:|---:|
| Selection ST | 2119663 | 8668 | 1546839 | 8668 | 1538171 | 23062781 |
| Low runs LR | 2270674 | 83934 | 1968165 | 83934 | 1884231 | 21178550 |
| Short sieve IS | 3782888 | 22542 | 648781 | 22542 | 626239 | 20552311 |
| Rank sharing RS | 219938 | 102779 | 148115 | 69213 | 78902 | 20473409 |

This scenario still requires the original replay cuts, successful
integration, all corresponding proofs and a fresh size measurement.
The 22, 81 and 68 literal kernel-check markers in the three data
families respectively remain equal in number. The text check cannot
establish that the same obligations pass. The selection probe module
is for development only. All local dependencies of the trial files
occur in the planned inventory or the four trials.

Run `python3 -I -B docs/reduction/scripts/TrialUnion2752.py DIR` with
the ProofBudget inputs plus a trials directory containing exactly the
following Lean files with prefix Uniform2752.

* 2a54a2d0d, RetainedSelectionTab followed by a numeric suffix, eleven files.
* 93328f60f, LowTables parts and LowTripleReplay, thirteen files.
* 165513edf, InteriorBandSieveSetReplay, six SetsData files and ShortData.
* 669eb88f6, FinalPProductStepsR files 6, 7, 8 and 8N.

An independent W17 header audit matched all 217 old theorem statements
in order and namespace across the thirty replaced table modules.
It used 125 low and 70 sieve declarations at cee444f0a plus 22
selection declarations at e9265d769. These are the same thirty blobs as
the frozen inventory. This is stronger than matching marker counts but
leaves elaboration and kernel checking open.
