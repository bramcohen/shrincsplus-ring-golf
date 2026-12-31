# Direct folded product cost probe

This is an isolated kernel measurement and loop count for
[DirectFactorFees](DirectFactorFees2752.md) with
[DirectCapPrice](DirectCapPrice2752.md). It does not establish
the retained budget.

## Probe

[DirectFoldCost](scripts/DirectFoldCost2752.py) takes a count
and stride. It emits one small import-free Lean file for J=9
using the recurrence at the end of DirectCapPrice, with
F=floor(modulus/3)+137. The initial value is F. A separate
integer calculation supplies the final residue. The checked
file had one additional blank line at end. Single-file local
checks used lean -M 8000 under a process group watchdog at
1.2 GB with a 12 second limit. All three printed

    'folded_cost' does not depend on any axioms

| iterations | stride | type checking | elapsed | sampled peak bytes |
|---:|---:|---:|---:|---:|
| 512 | 512 | 15.4 ms | 3.26 s | 369672192 |
| 4096 | 512 | 150 ms | 3.00 s | 462651392 |
| 4096 | 768 | 147 ms | 3.11 s | 468942848 |

SHA-256 of the emitted files in order, before adding the blank line,

    5ddaf5c6344a8bd1c6ff25a65af42a42d2e80eb105d6f59a48fe8598ef9d30a6
    db2af11643bad4c85a07169edd245f5ba675c7a30516f6d8f8c919f9c43ab4e2
    774faaa72588d16a5dac6519a63346b9627d841c3eb5e919b4df53b5e96075a0

Elapsed includes startup on a shared host. The sample gives
roughly 30–37 μs per iteration inside type checking. It says
little about the relative speed of the two strides.

## Loop counts

Run the same script without arguments. SHA-256 of stdout is
`047c6623d9f3cf1300e983881122a40e25595e5dd3910251073977c05ae2b949`.

Use K,j,b as in the grouped bill and w,d as in DirectFactorFees,
so d+w=p, and the old grouped index is p+b. Count the following
product sites without skipping zero coefficients.

* Fix q,K,j,b,w. For each s≤K−j count 16 rear applications
  in the fine case and one in the coarse nonempty case. Use
  the low or high ticket if w+s≤12 and high otherwise.
  The low case can require both versions if d+r crosses 12.
  Share the results over d and split the high version by
  w+s≤12. There are 2133923 applications and 1344848 scale
  multiplications **per version** before skipping zeros.
* For each further d charge one region for w≤12, another
  when also d≤12<d+w, and one when w+K−j>12. The first uses
  the early region alone when d>12. Multiply each front by
  the corresponding U and take one outer product per region.
  The fine counts are 3719205 and 247947. The coarse counts
  are 1445769 and 1445769.
* There are 215328 coarse tuples with an additional empty
  rear, counting once per p. This term can require two
  multiplications even if the scale is precomputed.

The script reports a single version of the rear and one
empty product, totaling 10552789 sites. Charging two versions
throughout and two empty products gives 14246888 sites.
At 37 μs per site this would be about 527 seconds for one pass.
It omits table construction, indexing, accumulation, binomial
multipliers, shifts, bias checks, the direct prefix and all Walk
checks. The actual per-site mix includes products with a short
factor, reversed applications and extractions. The model also
omits export and verifier replay. It cannot support a 1400
second combined claim. In particular it would be premature to
mark the timing row as accepted.
