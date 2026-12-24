# Reduction notes

These are paper arguments for the security bound. Each row says which
part has been reproduced. A reproduction checks the stated finite
calculation. The open hypotheses in the notes still need proofs.
See [the project checklist](../CHECKLIST.md) for integration status.

| Note | Status | What to check |
|---|---|---|
| [Dependencies](Uniform2754WorkerThreeDependencies.md) | Paper, unrefereed. Arithmetic reproduced. | Map the installed comparison to the sampled proof. Check the ten-load pool and the counterexample to the warm hypothesis `Current` at the cited revision. |
| [Warm](Uniform2754WorkerThreeWarm.md) | Paper, unrefereed. Integer checks reproduced. | Prove the no-ticket rate on physical histories. Check the idle-owner counterexample, the rate change and the required rebuild. |
| [Trace](Uniform2754WorkerThreeTrace.md) | Paper, unrefereed. Arithmetic and finite examples reproduced. | Check the law within each class, the order of the averages, the timing of the charges and the uncovered events. |
| [Threshold](Uniform2754WorkerThreeThreshold.md) | Paper, unrefereed. Interval arithmetic reproduced. | Compare the sufficient installed estimate with the necessary one for the physical comparison. |
| [Prefix fold](Uniform2754WorkerThreePrefixFold.md) | Paper, unrefereed. Transition and sample row tests reproduced. | Check the grouped recurrence, discard bound and conversion to moments. Section 7 lists the implementation checks. |
| [Deep](Uniform2754WorkerThreeDeep.md) | Paper, unrefereed. Price arithmetic reproduced. Some route lemmas are absent from main. | Check the use of Early and Guard in the sufficient test and the delta, terminal, selector, reserve and grouping hypotheses. |
| [Partial](Uniform2754WorkerThreePartial.md) | Paper, unrefereed. Both menus reproduced. | Check the first appearances, longest gap and two-side calculation for all 622 incomplete events. |
| [Guard](Uniform2754WorkerThreeGuard.md) | Paper, unrefereed. Joint rows and prices reproduced. | Check the center count in the prefix proof and the inventory bound for H. The resulting condition on B is 861,162,770 ticks under the Deep hypotheses. |
| [Early](Uniform2754WorkerThreeEarly.md) | Paper, unrefereed. All 129 rows reproduced. | Check the original weights and the bound of 395,776,955 ticks on the full early sum B. |
| [Sites](Uniform2754WorkerThreeEarlySites.md) | Paper, unrefereed. Wave and geometry checks reproduced. | Check simultaneous contacts, reuse of a label and the guard columns. |
| [Sweep](Uniform2754WorkerThreeEarlySweep.md) | Paper, unrefereed. All 78 high-load rows reproduced. | Check the selection factors and elimination in order of increasing date. |
| [First](Uniform2754WorkerThreeEarlyFirst.md) | Paper, unrefereed. All 51 low-load rows and alternate finite checks reproduced. | Check the images of live gaps, the maximum over deleted sites and the exit limits. |
| [Projection](Uniform2754WorkerThreeProjection.md) | Paper, unrefereed. Finite examples reproduced. | Verify the maximal keep on each table and the minimum charge for an unrestricted projection. The installed mass inequality is open. |
| [Salt](Uniform2754WorkerThreeSalt.md) | Paper, unrefereed. Finite examples reproduced. | Check the first public match, the remaining slot credit and the independence required for the extra draw. |
| [Paid](Uniform2754WorkerThreePaid.md) | Paper, unrefereed. Finite examples reproduced. | Check the exchange on each fibre and the credit for overlapping charges. The installed comparison still needs proof. |
| [Rejections](scripts/Uniform2754WorkerThreeRejections.py) | Reproduced. | Verify the source and output hashes and check that all 34 single edits to the finite examples trigger assertions. |

The companion programs use Python 3.11 or later. Run each command
from this directory with assertions enabled.

```sh
python3 -IB scripts/Uniform2754WorkerThreeDependencies.py
python3 -IB scripts/Uniform2754WorkerThreeTrace.py
python3 -IB scripts/Uniform2754WorkerThreeThreshold.py
python3 -IB scripts/Uniform2754WorkerThreeProjection.py
python3 -IB scripts/Uniform2754WorkerThreeSalt.py
python3 -IB scripts/Uniform2754WorkerThreePaid.py
python3 -IB scripts/Uniform2754WorkerThreeRejections.py
```

The prefix check also needs a C++17 compiler with 128-bit integers
and Boost.Multiprecision headers.

```sh
python3 -IB scripts/Uniform2754WorkerThreePrefixFold.py
python3 -IB scripts/Uniform2754WorkerThreePrefixFold.py --sample
python3 -IB scripts/Uniform2754WorkerThreePrefixFold.py --row 16 29 26 110
python3 -IB scripts/Uniform2754WorkerThreeDeep.py --audit-only
python3 -IB scripts/Uniform2754WorkerThreePartial.py --audit-only
```

The last two commands omit the long prefix and side calculations.
[Deep §6](Uniform2754WorkerThreeDeep.md) and
[Partial §6](Uniform2754WorkerThreePartial.md) give the full runs.
The partial program includes the complete price calculation in Deep §5.
[Guard §6](Uniform2754WorkerThreeGuard.md) gives the separate run for H.
The [early replay](Uniform2754WorkerThreeEarly.md) gives the separate run for B and the alternate checks.
