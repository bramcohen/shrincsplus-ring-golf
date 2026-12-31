# A shared terminal lemma for the sixty area lanes

This concerns only the heavy Total bodies in
generators/AreaForward/side_gen.py, outside the current S roots.
Keep the two cap tests, E≤I, the static sweep conditions,
the side checks, the bill comparison and the final LaneFact.

## Statement

For arbitrary q,t,L,K,N, template sweep s, side output functions
oL and oR, and rational B,X, assume

* 1≤L≤2048, s.m=0, Sw.Good s, L+s.D≤s.L+1 and 0≤X.
* For all j<11 and i<s.h, s.E j i≤s.I j i, and for
  (a,T) equal to (2,s.I) and (1,s.E),

      capFee B ((s.p:ℚ)/1000) X s.h i a / 2^(11+i-j)
        ≤ (T j i : ℚ)/s.Q.

* Both side check families chkL and chkR, coverage for each
  and the bill hypothesis of areaSweepGenerated with KL=KR=K,
  these outputs and this N.

The target is

    Stem.D1.LaneFact q t L s.h s.p B X ((N:ℚ)/(s.scale:ℚ)^2).

For the variable partition replace only the side and coverage
interface and use the partition analogue of areaSweepGenerated.
The E and I tests are independent of the sweep grouping.

## Proof

Introduce v,r,hr,hbase,hh from LaneFact. Rewrite the cap tests
from B to v.base using hbase and from s.h to Secondary.height t L
using hh. Apply capIE with hr and X nonnegative. This yields
both layerFee tests for Terminal.grid at this r. Rewrite the
E≤I comparison using hh as well. Apply areaSweepGenerated to
v, Terminal.grid, r, X with the supplied length, sweep, layer,
side and bill hypotheses. Its conclusion has parameter s.m,
which is zero, proving exactly the target. Keep this last
hypothesis explicit when generalizing away from a closed template.

Use a single constructor for the static Good fields and the
two finite cap checks. Supply its proofs by kernel decisions
per instance, with the named checked sides and bill as separate
arguments. The generic lemma needs no enumeration of t or q.
Retain the generic axiom reports and each final lane report.

## Census update

| Source ID | Time ID | Stage | Owner | Evidence | Δ μG | Δ B | Δ s |
|---|---|---:|---|---|---:|---:|---:|
| 10.7.6.2 | 11.5.6.2 | 3 | astra-w17 | AreaLaneShare2752 | 0 | −88660 | 0 |

Run `python3 -I -B docs/reduction/scripts/AreaLaneShare2752.py`.
Output SHA256
`9e7d6e6d4bf4c4a37890d4d66f7005dab06f8247eab227c3ab4e5637058e01a6`.
Replace interpolated names and parameters by one byte each
for a conservative old estimate. The seven theorem bodies
and statements cost at least 2361 B per lane excluding comments,
reports, blank lines and headers. Reserve 650 B per application
and 14000 B for shared proof machinery and reports. Medium risk.
No credit for eliminating repeated elaboration. This replaces
a piece of the generated supplier and is disjoint from the
output lists of AreaOutput2752. No root-level credit.
