# Reduction notes

These are paper arguments for the security bound. Each row says which
part has been reproduced. A reproduction checks the stated finite
calculation. The open hypotheses in the notes still need proofs.
See [the project checklist](../CHECKLIST.md) for integration status.

| Note | Status | What to check |
|---|---|---|
| [Dependencies](Uniform2754WorkerThreeDependencies.md) | Paper, unrefereed. Arithmetic reproduced. | Map the installed comparison to the sampled proof. Check the ten-load pool and the secondary limit with the higher warm price. |
| [Trace](Uniform2754WorkerThreeTrace.md) | Paper, unrefereed. Arithmetic and finite examples reproduced. | Check the law within each class, the order of the averages, the timing of the charges and the uncovered events. |
| [Threshold](Uniform2754WorkerThreeThreshold.md) | Paper, unrefereed. Interval arithmetic reproduced. | Compare the sufficient installed estimate with the necessary one for the physical comparison. |
| [Prefix fold](Uniform2754WorkerThreePrefixFold.md) | Paper, unrefereed. Transition and sample row tests reproduced. | Check the grouped recurrence and the cost of dropping small entries before using its moments. |

The companion programs use Python 3.11 or later. Run each command
from this directory with assertions enabled.

```sh
python3 -IB scripts/Uniform2754WorkerThreeDependencies.py
python3 -IB scripts/Uniform2754WorkerThreeTrace.py
python3 -IB scripts/Uniform2754WorkerThreeThreshold.py
```

The prefix check also needs a C++17 compiler with 128-bit integers
and Boost.Multiprecision headers.

```sh
python3 -IB scripts/Uniform2754WorkerThreePrefixFold.py --sample
```
