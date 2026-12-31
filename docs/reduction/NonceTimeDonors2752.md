# Time sensitivity with CPU donors

| ID | Stage | Owner | Risk | Evidence | Δ μG | Δ B | CPU s |
|---|---:|---|---|---|---:|---:|---:|
| W22.TR4 | 2 | astra-w22 | high | H with TR1 | 0 | 0 | 91474.87 total |
| W22.TR5 | 2 | astra-w22 | high | TR3 after cuts at cap 20 | 0 | 0 | 67833.19 + 8431r total |

Both are alternatives to NonceTimeRank2752 at da60e4f09.
Resource deltas are for the accounting change alone. Charge
the selected parent cuts once, with their bytes and μG.
Reproduce with `python3 -I -B docs/reduction/scripts/NonceTimeDonors2752.py cpu`
using the H table of group, module, elapsed, user and system
times. The script checks the digest.

## Which costs change rank

Replace only the two elapsed donor extrapolations in TR1.
G9.2 has two jobs, 8.10 user plus 16.15 system, occupying
78.42 elapsed seconds. G1.3.4 has three, 15.42 user plus 17.51
system, occupying 57.11 elapsed seconds. Use the same 147 and
162 counts as ResourceLedger2752 at b8ee8499f. G9.3 becomes
1782.375, G1.5 becomes 1778.22, saving 5287.215 on paper.
Neither conversion accelerates a job. Even this sample's
system costs alone project to 1187.025 and 945.54 seconds.
A donor's idle time may still reappear as a scheduling loss.

Ranks 1–6 stand. Ranks 7–10 become offers, residual launches,
interior and StepG. For StepG use the guard reduction already
in PC, 3555.35 to about 3199.82, only under its proof conditions.
The other three use T8–10 in NonceTimeCuts2752 at 5a25dd03a.
The rank donor is extra outside the residual inventory. For
the rim donor alone a further 147·5.76 launch subtraction
is plausible since TR1 includes launches on the 756 rim names.
It leaves only 935.655 for rim bodies, below the 1250 planning
allocation. Treat this as an optimistic sensitivity only.
The 147 vs 756 scope mismatch remains.

## Gate test

Use PC in place of PB and grant T1, T4, T9, T10 in full.
With 56 lanes TR4 drops to 76158.67, still 2079.34 ideal wall
seconds over. With the extra rim subtraction even 75311.95
needs another 3311.95 CPU seconds saved, or 6911.95 at 95%
utilization. Replacing the resulting lane cost by the 60-lane
8127.552 raises those totals to 79007.53 and 78160.81.
Any scalar C replacement, replay and supplier additions
outside these scopes consume further time.

For a separate test start with TR3, which omits separate
rank pricing. Use the same cuts including the 517-launch
target. Only 4166.81 CPU seconds remain at ideal utilization
for all 8431 missing bodies plus omitted work. Thus r, the
average CPU seconds per missing body, must be ≤0.49423 even
with zero other work. At 95% it must be ≤0.06724. Keeping
783 launches reduces the ideal threshold to 0.31250.
At 4.46 the cap-20 estimate is 105435.45. Even if all but
935 missing bodies were free, 935·4.46 exceeds 4166.81.
This makes further inventory elimination and direct timing
of retained bodies essential. The cut package alone cannot
justify a pass. No supplier allocation is an observed bound.
