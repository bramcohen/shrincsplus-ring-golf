# Reference rates for unwritten section 3 and 6 proofs

Use scripts/WholeRates2752.py with the queue builds directory as its
only argument under python3 -I -B. Stdout gives the 28-module sample
and stderr the rate table. Both are TSV. SHA256 in that order

    efc43c8f75efae9507f3e585ed674ac0a19a6d1f538dd62c64c1f500251be4ef
    7cf9c855576547c38ee78e749b03bd7669abb98ba07f208a92c6a5820a2a7856

Use each named historical module once. The sample deliberately covers
different tasks and scales. For repeated names use the early complete
observation pinned in PLAN, without minimizing CPU. The sample spans
ten jobs. Require a unique manifest entry in state build, byte-for-byte
source SHA256, nonempty olean, no logged failure, one real/user/sys
triple and one maximum RSS. This is module evidence even when other
targets in that job failed. No costs are imputed to cache hits.
Count explicit theorem or lemma headers including private ones and
count def separately. Check the header scan against every corresponding
word in these particular sources. No generated internal declarations
or structures enter the count.

## Pooled unit rates and heterogeneity

CPU is user plus system. Use decimal kB, 1000 raw UTF-8 bytes. Divide
the class total by total declarations or bytes. Brackets give observed
module extrema, not uncertainty bounds. The TSV adds module medians,
raw RSS bytes, and analogous spreads for the clipped body sensitivity.

| Class | n | CPU s/theorem [range] | CPU s/kB [range] | Body s/theorem | Body s/kB |
|---|---:|---:|---:|---:|---:|
| bounds | 4 | 4.699 [2.968,7.175] | 25.783 [19.383,36.456] | 4.561 | 25.025 |
| front | 4 | 3.140 [2.729,3.545] | 1.887 [1.334,3.950] | 2.932 | 1.762 |
| prefix | 4 | 2.643 [1.502,7.990] | 2.531 [2.108,4.010] | 0.099 | 0.095 |
| ticks | 4 | 2.364 [1.080,3.521] | 0.892 [0.757,1.195] | 1.580 | 0.596 |
| rates | 4 | 4.822 [1.448,7.408] | 17.945 [6.583,29.188] | 4.385 | 16.318 |
| walk | 4 | 2.114 [1.391,6.195] | 3.196 [2.495,6.922] | 0.610 | 0.922 |
| late | 2 | 6.975 [4.367,14.800] | 2.999 [1.956,7.542] | 2.275 | 0.978 |
| concrete | 1 | 0.048 | 0.141 | 0.034 | 0.099 |
| rank | 1 | 1.143 | 2.170 | 1.136 | 2.155 |

## Transfer rules

* For section 3 use bounds on generated upper and lower arithmetic
  certificates with comparable expression size. Four shards have
  exactly 68 theorems each and CPU from 201.82 to 487.89 s. Carry
  the spread even with exact counts. Use front on Heavy main or extra
  rate tables checked against a walk, sampled at 30 and 66.
* Use prefix for small structural scheduling, visit and matching proofs
  in Heavy. Use concrete only for generated reorientation cases, rank
  for grouping and digit multiplicity proofs. These two singletons
  cannot estimate within-class variation. No sampled module measures
  a complete H221 calculation.
* For section 6 use ticks on interior band row certificates (q = 4,
  12, 20, 28). Use rates for numerical forward and rear checks and
  walk for the associated evaluation and interface proofs. FourEvens
  reaches 11020271616 B. Historical measurements include outliers
  above the prospective 10 GB pilot screen.
* Use late on the final table lookup and invoice connection only.
  The two timed modules do not measure a new pooled recurrence or
  area sweep. For dense numerical work compare ticks and rates as
  separate sensitivities or retain a dedicated operation count.

Choose either theorem count or source kB per row. A census step need
not equal one theorem. For comparable standalone jobs use gross rates.
If charging launches separately, the body columns use
max(0,user−3) + max(0,system−6.40) per module. This is a sensitivity,
especially fragile for tiny prefix proofs. Never add both CPU estimates
or sum peak RSS across a serial schedule. Replace a placeholder only
once. No replay charge is included. The bytes here precede minification.
