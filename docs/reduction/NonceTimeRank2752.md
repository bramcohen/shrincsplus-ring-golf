# CPU order after ProductBatch, Fuse and conditional LC

| Census | Stage | Owner | Risk | Evidence | μG | Δ B | CPU s |
|---|---:|---|---|---|---:|---:|---:|
| W22.TR1 · 11.1–3 | 2 | astra-w22 | high | NonceTimeRank2752.py · census scenario | 0 incremental | 0 | 96762.09 total |
| W22.TR2 · 11.1–3 | 2 | astra-w22 | high | same · coverage scenario | 0 incremental | 0 | 120752.34 total |
| W22.TR3 · 11.1–3 | 2 | astra-w22 | high | same · zero untimed sensitivity | 0 incremental | 0 | 83150.08 total |

These are alternatives. The time gate **fails in all three models**.
The old partial 114442.56 CPU s and its 21221.28 wall s gap are a
different inventory. Do not add the gaps. This prices the requested
LC scenario even though GateVerdict2752 at b8ee8499f suspends LC.
Do not rely on LC before validating the changed callers.

## Ordered census scenario

Use StepCensus2752 and ResourceLedger2752 at b8ee8499f. Entries
marked M use successful user plus system times. R means measured
residual after a launch deduction, P a priced scenario, A a planning
allocation used as a placeholder. A is particularly weak as a
forecast. Within a residual family take the larger of the observed
body subtotal and its allocation when no other model is given. This
is a family floor for planning only. No allocation is evidence that
the missing files fit. Carry G5.3 inside G5. Combine the signer and
the two verifier portions in their own families.

| Rank | Component | CPU s | Basis |
|---:|---|---:|---|
| 1 | Heavy H221 | 11623.00 | P 11.6.2 |
| 2 | PB contractions | 8988.54 | P 11.7.1 |
| 3 | PB weighted terms | 8888.72 | P 11.7.1–2 |
| 4 | Late incomplete lanes | 6083.53 | P 11.6.5 regular 56 |
| 5 | Late direct | 6000.00 | P 11.6.5 |
| 6 | Scalar A,B,D,E and related | 5937.17 | M without failed C |
| 7 | Rim arithmetic | 5763.87 | P 11.5.9.3 elapsed donor |
| 8 | PB offers | 4641.40 | P 11.7.1 |
| 9 | Residual launches | 4510.08 | P below |
| 10 | Interior binary | 3877.47 | P 11.6.4 |
| 11 | PB StepG | 3555.35 | P |
| 12 | Rank and bridges | 3083.94 | P 11.5.1.5 elapsed donor |
| 13 | PB adapters | 3000.00 | P |
| 14 | Retained direct and joint walk | 2694.08 | P 11.6.3 |
| 15 | Chain outside Product | 2652.55 | R |
| 16 | Signer | 2338.72 | R |
| 17 | FullLow | 2294.55 | M |
| 18 | PB other cell | 1974.12 | M plus imputation |
| 19 | Shared dependencies G9.8 | 1312 | A |
| 20 | Transport and Outside | 1224.82 | R |
| 21 | Paired and ordinary | 900 | A |
| 22 | Other shared Product banks | 698.46 | M |
| 23 | Verifier | 641.24 | R + 11.6.6 |
| 24 | Quiet and guard | 600 | A |
| 25 | Other FinalP and columns | 578.48 | R |
| 26–28 | Cache, nonce, payment | 490 each | A G3.1,3,4 |
| 29 | Grid and comparisons | 470 | A G3.5 |
| 30 | Measure and lookup | 460 | A G3.2 |
| 31 | Image and switch | 300 | A |
| 32 | Keygen | 200 | A |

Ideal wall **48381.04 s**, gap **12381.04 s**. Elapsed donor
seconds here count one occupied worker each. G9.3 is a 147-file
donor extrapolation with no direct S observation for 756 files.
G1.5 is a sensitivity for 162 files, additional only if still
required outside PB. The two donor amounts can include setup.
Removing both entirely still leaves 43957.14 ideal wall s.
G9.1 has no separate launches in S. G6.3 has no separate estimate
in 11.6.5, reserve its 300 s allocation if outside the direct
and lane costs. ScalarCellsC replacement, remaining suppliers,
proof additions, memory stalls, export and kernel replay are
unpriced. No finite upper bound on those omissions is inferred.

## Product bookkeeping

Apply ProductBatch2752 at 0cc2e83de with a=2, b=1.5. Of the
83832.01 measured CPU s, retain 8930.18 shared. The 55749.16 Step
basis gets multipliers 132028/844460, 121539/(4·376365) and
3·1885129/(8·4572309). Use 20% of 17238.08 for StepG. Scale all
four by 33/32. Other cell is 1914.59 + (1914.59−9.55)/32 and
adapters cost 3000. Sum 39978.3122, rounded to 39979 for TR2/3.
Fuse at 1ae4bcd6d keeps the PB forecast pending measurement.
Its 206530 fewer terms would save 973.83 CPU s at equal rates.
Taking that entire credit leaves ranks unchanged. Never add it to
a forecast already using the merged count. PC at 0b121828e is a
30452.08 replacement, not a saving on top of its components.

## Coverage cross-check

Run `python3 -I -B docs/reduction/scripts/NonceTimeRank2752.py rest8847.tsv manifest.tsv BUILDS ProductTimes.tsv`
with the NonceRestGate and NonceTimeGate frozen reports and
the SignerBoundary manifest. The script checks input digests.
Report SHA256 with LF
`3850baa7e419314d18b28b887bb564fbd4a2a02ac3e5bdaf6d3fec62c5034c2c`.
Do not use a new source snapshot silently.

Remove 124 whole names by NonceLedgerAudit, no mixed credit.
Take the 2019 four-root names after the 58 bypasses at 090ff7f46.
They replace 731 overlapping R names. Seven other R names are in
the bypasses. Keep the remaining 500 R provisionally as separate
supplier risks. Restore any bypasses still used externally.
Of the 2019, 452 have source-matched successful times from the
three SignerClosure jobs, choosing minimum CPU per name. Together
they cost 4774.26 CPU s, including 2595.02 system. Same source
does not imply the same dependency cost.

For the 7485 residual S, 500 R and 2019 signer modules combined,
1573 measured cost 7060.72 user plus 10014.04 system. Debiting
min(5.76, CPU) once per measured name removes 9024.31, leaving
8050.45. The fixed charge from 11.6.2–6 is 30610.545242.
Thus TR3 costs 39979 + 30610.545242 + 8050.45 + 4510.08 or
**5575.04 ideal wall seconds over** with every untimed body
free. TR2 adds 8431·4.46, giving **24376.17 wall seconds over**.
These use the 11.6 partial lane model and omit extra Rank.
Replacing 56 lanes by the 60-lane 8127.552 model adds 2044.022
CPU s. G5.3 could overlap by 190.84 in TR2. Replacing PB by PC
still leaves 811.58 wall s over in TR3. The script prints every
group with observed and missing counts. In TR2 the top ten are
G9.8, G2, signer increment, contracts, weighted terms, G6.2,
G6.1, Scalar, G9.5 and offers. G9.8 has only 164/3386 samples
and G9.5 only 4/1287. Do not claim their extrapolations as timings.

## CPU and system costs

Uniform2754GatePlan at b8ee8499f lines 25 and 44 cites RULES.md:240.
It gives two CPUs, 24 GiB and ten hours including replay. This
is a 72000 CPU-second ceiling at full use. It does not promise
two simultaneous Lean processes or two-way speedup for any proof.
One equivalent worker per CPU gives the ideal division above.
A single runnable job occupying one CPU for t seconds adds t/2
wall seconds versus perfect overlap. Do not subtract measured
system time from CPU or add elapsed contention to CPU.

Charge 624 + 42 + 117 residual launches at 5.76 CPU s each.
This is a startup sensitivity from G8.3, not a measured import
timer. Credit no further system saving on PB, the fixed bills
or the signer. After the clipped deduction the measured residual
system component lies between 1262.76 and 6956.24 depending on
the unknown division of savings between user and system. For each
job of cost c with system s and deduction d, sum max(0,s−d)
and min(s,c−d) respectively. Newly charged launches are separate.
Their ideal wall cost is 2255.04 s or 4510.08 s if wholly serial
and unoverlapped. Changing the first two bundle caps to 20 saves
1532.16 CPU s or 766.08 ideal wall s, subject to actual order,
memory and entry checks. This is far short of TR3 even on its own.
A valid package must fit Product, supplier and replay files too.
