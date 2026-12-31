# Heavy row accounting and date scheduling

This crosswalk uses [HeavyStepCensus](HeavyStepCensus2752.md) at
114e05f7c and the projected H3 alternative in
[HeavyLeanPlan](HeavyLeanPlan2752.md). It preserves the same theorem
and price across all schedules. No Lean timings are claimed.

## Census fields

Use the most specific matching prefix, inheriting a reference to the
same cost for every descendant. Count each contribution only at its
root. Digital charges below are in µG, with exact values given by
the fractions. All four tick entries have denominator 1048576.

| Prefix | Charge | Source bytes | Checking s | Peak GiB | Trade |
|---|---:|---:|---:|---:|---|
| 3.1 sweep | 5284316 ticks | 273951 | 446–1220 | 0.0095 payload | no |
| 3.2 first | 390492639 ticks | shared F | shared F | shared F | no |
| 3.3 middle | 9286386 ticks | F and D | F plus unknown | F plus unknown | no |
| 3.4 final supplier, projected | 236771465 ticks | D + 461824 | 1691–3238 | 3.59 payload | schedule |
| 3.5 assembly, both_le contribution only | 109 × 4002 / 4379 | shared | unknown | unknown | no |
| 3 total | 56344867949 / 79167488 | 14928558 | partial only | unknown | summary |
| 3.6 measurements | no added charge | reference 3 | reference 3 | reference 3 | no |

The projected supplier goes directly to large_rows. The old pointwise
3.4 interface would charge 114961936 ticks instead, with a different
implementation. Never attach the projected price to a proof of those
pointwise caps. Resource rows for the 408-date inventory remain
historical comparisons under this substitution.

* F covers the five retained globs in [HeavyResourceChecks](HeavyResourceChecks2752.md)
  once, 12653262 bytes by path. The partial 4479–4651 s per pass in
  [HeavyGateEstimate](HeavyGateEstimate2752.md) gives 8958–9302 s if
  charged twice. The reported 6.6 GB front sample corresponds to about
  6.15 GiB if decimal. This is only one component.
* D is the 1539521-byte Heavy donor inventory. The projected additions
  are 434176 common bytes, 18432 date bytes and 9216 leaf bytes for
  nine leaves. Total source is the seven-glob estimate plus 461824.
  Some donors may disappear and other dependencies are absent.
* At 52000 and 19000 units/s the partial times sum to 11095 and 13760 s
  respectively. Units differ between sweep entries, selection checks
  and packed runs. Even the faster scenario exceeds 6900 s. The
  front estimate alone exceeds the joint time allocation when charged
  twice. First measure front replay and identify repeated calculations.
  The 24 resource rows stay at stage 2.

## Minimizing time at fixed peak payload

For each of the nine endpoints use bit j−36 for date j. For a nonempty
mask A take the union of the logged paths of its dates as in
HeavyLeanPlan. Let r(A) be the sum of the run counts on these distinct
layers. For payload limit P GiB permit A if r(A) ≤ floor(P × 2^20),
assuming a KiB per run. At rate v runs/s count six seconds per leaf.
Compute

    C(0) = 0
    C(S) = min [r(A) + 6v + C(S ∖ A)]

over permitted subsets of S containing its least bit. An empty minimum
is infeasible. Each partition contains exactly one such part through
the least bit. Removing it gives a smaller partition and adjoining it
to any partition of the remainder is feasible, proving the recurrence
by cardinality induction. Sum C(255) over endpoints. Include 346 s
per pass outside this sum. This optimizer assumes leaves never span
two endpoints and layers are shared only inside one leaf.

Sum the date outputs over disjoint masks **before** rounding the endpoint
extension. Shared prefixes are recomputed from the identical state with
the same accumulated loss. Each date contributes once. Thus scheduling
consumes zero additional µG, including for nonconsecutive dates.

| Payload limit GiB | Leaves | Runs | Largest leaf | Bytes incl. D | Two passes at 19000/s |
|---:|---:|---:|---:|---:|---:|
| 1.00 | 32 | 28828581 | 1037637 | 2024897 | 4111 |
| 1.25 | 24 | 26737333 | 1264558 | 2016705 | 3795 |
| 1.50 | 20 | 25601680 | 1570565 | 2012609 | 3627 |
| 2.00 | 17 | 24914889 | 2060361 | 2009537 | 3519 |
| 2.75 | 11 | 23546766 | 2821466 | 2003393 | 3303 |
| 3.75 | 9 | 23157000 | 3755584 | 2001345 | 3238 |

Use nine leaves where memory permits. If a four-date split was planned,
at 2 GiB instead use hexadecimal masks 3c and c3 at the first two
endpoints, fc and 03 at the next six and ff at the last, in script
order. This saves 62 s and 1024 bytes and reduces the largest leaf by
95688 runs. At 1.25 GiB the 24-leaf plan saves 433 s and 12288 bytes
against aligned pairs. These source differences assume the same wiring
cost per leaf. They exclude any extra mask decoding code.

I replayed [heavy_projected.py](scripts/heavy_projected.py) and obtained
the digest in HeavyProjectedLoads2752. I also compared the optimum to
direct enumeration of all 4140 partitions per endpoint at each of the
twelve quarter-GiB limits from 1 to 3.75. The costs agreed. For a kernel
pilot record actual shared reductions and peak process overhead before
selecting the payload limit.
