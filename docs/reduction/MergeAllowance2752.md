# Peak memory allowance for merged files

Use **4 GiB above the member screen for a merge** as a provisional
stress case. Add zero for a singleton. Only one pilot has a complete
matched control. The data do not establish a 90% safety guarantee.

## Observations

Use the unprofiled, full-check WholePilot wrappers at `4fd523b6f` in
[the measurement protocol](MeasurementProtocol2752.md). For each
bundle subtract the maximum observed member RSS from its process RSS.
All measurements below are bytes. Count members once and take the
largest validated peak on repeats.

| Bundle | Members observed | Merged | Largest observed member | Member peak | Difference |
|---|---:|---:|---|---:|---:|
| B003 | 17/17 | 6,919,290,880 | Alias29Eval4207 | 4,326,129,664 | 2,593,161,216 |
| B009 | 68/72 | 6,250,086,400 | Alias29MEval4401 | 3,501,146,112 | 2,748,940,288 |
| B032 | 32/40 | 7,196,590,080 | Alias29ContactsOrient | 6,254,624,768 | 941,965,312 |

B003 uses orig003, removing the terminal probe comment for comparison.
B009 uses minctl2. B032 draws on minctl1, minctl2, untimed40b and
norvt2. Require the original body with imports removed to occur in
the wrapper. For the individual runs require a completed trace,
manifest source digest and unique RSS measurement. Compare nonblank
lines after stripping surrounding whitespace. This allows indentation
differences and does not establish identical dependencies. The
individual observation ledger has SHA256
`a02d21ffa65e567749d35fdbb033c987eef711f895899cf9f4c358c9e1284bb4`.

For a fixed collection of member runs, including missing peaks can
only increase their maximum. Thus the last two differences are upper
proxies for those collections. A different import environment can
change the peaks in either direction. Profiling and skip-mode repeats
are not independent bundles. Failed low-width and Q6Prefix runs are
censored. The available Q6 modules perform different checks, and no
complete split control was found. Counting a failed peak as a completed
merge would understate risk.

## Prediction and limits

Fit a constant to the three differences in GiB. The mean is 1.95083
and the sample standard deviation is 0.93255. The middle-sized group
has the smallest difference. Three selected bundles do not support
estimating a slope by member count.

Under the working assumption of independent normal differences with
common mean and variance, a new observation minus the sample mean has
variance 4/3 times the population variance and is independent of the
sample variance. Dividing by the sample standard deviation times
√(4/3) gives Student t with two degrees of freedom. Its 0.90 quantile
is 1.88562, giving the one-sided prediction

    1.95083 + 1.88562 × 0.93255 × √(4/3) = 3.9813 GiB.

This calculation treats both proxies as observations. It provides a
nominal planning value only. Even with continuous exchangeable samples,
the rank of the next gap is uniform among four ranks, so the sample
maximum would cover only three quarters of next draws. Nine independent
representative complete pairs would give 9/10 marginal coverage by that
rank rule. Neither rule controls the maximum over a whole submission.

## Applying the screen

For each entry take the largest member screen, using 10 GiB for a
missing peak, then add the allowance once. With a 4 GiB reserve,
simultaneous screens must sum to at most 20 GiB. The two layouts
below differ in their section boundaries. These are static counts.

| Plan | Entries screened | Merges | Fully observed merges | Above 10 GiB with +2 | Above 10 GiB with +4 | Above 16 GiB with +4 |
|---|---:|---:|---:|---:|---:|---:|
| bnd-21-3 | 995 | 707 | 81 | 639 | 679 | 3 |
| bare-21-off | 963 | 679 | 81 | 611 | 651 | 3 |

Both maxima become 19.1842 GiB with +4. Prioritize measuring those
three large entries. An entry at
that peak leaves only 0.8158 GiB for a second process. The projected
sum of process peaks is a scheduling screen. The verifier measures
aggregate cgroup memory and charges shared pages differently.

W17.PK9 · stage 2 · astra-w17 · evidence above · 0 μG, 0 production B,
0 measured seconds saved.

[ReaderPackMemory at aa14295dc](https://github.com/bramcohen/shrincsplus-ring-golf/blob/aa14295dc70451f9b8f866a9899ee551783d1513/docs/reduction/ReaderPackMemory2752.md)
tested splitting the three leaders. On Low21 the entry count rises
from 998 to 1,002 including the three non-helper entries, with three
forecasts still above 16 GiB. Isolating all 41 members above 12 GiB
costs 1,039 entries, or 1,007 under default placement. Neither
placement meets the entry limit. Measure the flagged helpers first.
