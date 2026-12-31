# Integral formula for the centered Fusion test

The 159 tests of [ReplayRoutes](ReplayRoutes2752.md) reduce to
108 exact moments and 51 sign checks. Here is a formula with
no intermediate table and a reason to avoid evaluating it by
direct enumeration. All statements concern c+h ≤ 28.

## Integral update

Use K = 32400 and G = 1020 K². Represent a contribution to a
table T at a cut v by integers w,U,V at common scale L. Its
contribution to T v i j is

    w L^(78−i−j) U^i V^j.

For guards take L = 1020. For every guard rank g, turns A,B
and mask m below 16, take w equal to g.w times the alternating
mask sign. Take U and V equal to the two avoid counts in sieve,
the first with the singleton positions and the second with
positions v. This representation includes the exceptional low
degrees by Uniform2754RimArithmeticSieve.guards_eq_sieve.

For a block, select a signed path of runSlots from the initial
cut to v, with pattern p, cost d and signed multiplicity s.
Select a word t with weight q. Let a,b,x,y denote a p t, b p t,
x 0 p t and y 0 p t from RimArithmeticDefRank. For each input
contribution at v output

    L' = LK
    w' = s q w
    U' = L a + b U
    V' = LK (A−d) + K V + L x + y U

where A is the signed block parameter. Use 56 for the late
block then −77 for the early block. Start the early block at
(0,0) and use its terminal cut to start the late block. Thus
the final scale is G. Define M c h as the sum of w U^c V^h
over the resulting contributions at that scale.

In Lean notation the intended theorem after defining M and
centered as above is

~~~lean
∀ c h : ℕ, c+h ≤ 28 →
  centered c h = (1070755200000 : ℤ)^(78-c-h) * M c h
~~~

### Proof

Fix a path, word and input contribution. Suppress the three
weights by linearity. In contract the incoming indices satisfy
i ≤ c+f and j ≤ h−f, hence i+j ≤ c+h. Thus truncated subtraction
in each exponent agrees with ordinary subtraction. The sum over i
of coeff p t c f i times U^i L^(c+f−i) is precisely
(La+bU)^c (Lx+yU)^f by expanding both powers and grouping by
the sum of the two chosen degrees. Out-of-range terms vanish
by the choose factors. The remaining sum over j gives
(L(A−d)+V)^(h−f) by the binomial theorem. Extract the common
L^(78−c−h). The rank factor K^(78−c−f) is K^(78−c−h) times
K^(h−f). Absorb the second into the j sum's power. Summing
over f now gives exactly (V')^h with factor (U')^c.
Restoring the signed weights proves the update. Apply it twice
and use the centered identity of ReplayRoutes. No positivity
of a signed coefficient was used.

## Which comparisons are needed?

Write the candidate cell as G^(78−c−h) times B c h. These
factors occur literally in the nonzero cells of the selected
triangle in EndExact78Closed2752 at 315d20a4c. Keep zero as
zero. To form the reduced comparison R c h, start with row c
of B and repeat adjacent differencing h times, replacing
(a,b) by b−256 G a. Take the first entry. At step k and
position j the removed common factor is G^(78−c−j−k).
Induction follows by factoring the smaller power out of the
two terms in step. In particular the h-fold difference at
zero has the same positive common factor as centered c h.

Consequently the precise unproved comparison is

~~~lean
∀ c h : ℕ, c < 6 → c+h ≤ 28 →
  if 0 < R c h then M c h = R c h else M c h ≤ 0
~~~

This is equivalent to the earlier toNat equality because the
factor is strictly positive. The candidate signs, in increasing
h starting at zero, are

| c | signs | exact tests |
|---:|---|---:|
| 0 | `00++++++++++-+-+-+-+-+-+-+-+-` | 18 |
| 1 | `++++++++++-++-+-+-++-+--+-+-` | 19 |
| 2 | `+++++++++--+-++-+-++-+-++-+` | 19 |
| 3 | `+++++++++-++-++-+-++-+-++-` | 19 |
| 4 | `+++++++++-+--+--+-++-+-++` | 17 |
| 5 | `+++++++++-+--+--+-++-+-+` | 16 |

The signs describe R only. The formula does not prove the
comparison with M. A proof of the comparison would cost zero μG.

## Size of the expansion

Group tree outcomes by the complete Branch fields and sum signs,
then group slot paths by pattern, final cut and total cost, dropping
zeros. These merges preserve every callback by distributivity.
The early pass leaves 28863 groups over 184 patterns and 14 cuts.
Summing the products of the early multiplicity of groups at each
cut with the number of distinct late groups there gives 506691220
pairs even before the two 315-word choices and guard sums.
Avoid materializing that product. Tabulating shared late moments
and distributing the early linear forms recovers the original
contraction strategy. This formula gives no independent size
credit beyond the conditional scenario in ReplayRoutes.

Run [FusionMoments2752.py](scripts/FusionMoments2752.py) with
python3 -I -B on the frozen Uniform2754RimArithmeticEndExact78Closed2752.lean
file from 315d20a4c. It counts groups, computes signs and tests
three individual coefficient examples at each target degree.
