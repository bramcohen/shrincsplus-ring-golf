# Twenty retained rates in one walk at load 29

Extend InteriorLoadBound2752 §§2–5 at b2173cee2 to the distinct
front rates of RetainedFrontSieve2752. Its 61 sentinel and
60^28 bound do not apply here. Use the actual rate list

    30 31 32 33 34 35 36 37 38 40 41 43 45 46 50 52 53 63 65 66

indexed from zero. Keep the triple branch separate. The output
needed is the pointwise front inequality at each recorded rate,
with no interpolation or monotonicity claim. Use the definitions
of Uniform2752InteriorBandSieveUpperRef at 9b5586cc3.

## Active intervals and a uniform level bound

Use q=29, S=2^224, B=2048, d=max(1,104g), and write F_j(r)
for the falling factorial. Skip m>29 and c>8(29−m). The first
unconditional stop is K=ceil(max(c,0)/8) ≤ 29−m. For j<K set

    U_j = m+j + ceil(B(c−8j)d / (12g max(d,1024(j+1))))

when g>0, and 67 when g=0. Put U_K=0. The stop at k is active
on [U_k,min({67} ∪ {U_j : j<k})). Indeed each earlier test
must have failed to stop, so intersect its strict upper bound
with the previous interval. This induction also handles empty
intervals. Never omit an earlier upper bound when skipping
an empty interval. Each rate is in exactly one resulting interval.

For l≤k the unrounded scaled value is A·F_{m+k}(r)/Z with

    A = S (12g)^k choose(i+l,l) F_l(k) 1024^l
    Z = B^(m+k) d^l ∏_{j<k}(c−8j).

Use the same level choices, including the terminal maximum, as
InteriorLoadBound §3. The numerator factors follow by multiplying
the successful smallLoop updates and l successive level ratios.
Here is the useful bound for **every** such l and 0≤i≤29.

For a successful update j the ratio

    R_j = (r−m−j)12g / (B(c−8j))

is strictly less than d/max(d,1024(j+1)). Each is at most one.
Use the last l inequalities with the weaker bound d/(1024(j+1)).
Their product cancels F_l(k)·1024^l/d^l exactly. Also
F_m(r)/B^m ≤ 1. Thus the unrounded result is at most
S·choose(i+l,l). For i+l≤57 this is ≤2^281. For i+l=58
the binomial is an integer strictly below 2^58 since there
are other positive terms in the binomial sum. Hence even after
ceiling the result is strictly below 2^282. This argument covers
k=l=0 and uses the comparisons only at the active rate.

## Pack at two widths

Require g≤128 in the input tables. Then d≤13312, and the factors
c−8j in Z lie in 1…232. Thus Z has at most 958 bits by bounding
the exponent by 11·29 + 8·29 + 14·29 = 957. In fact Z<2^957
since k=l=29 would require factors strictly below their bounds.
Set s=176+bitLength(Z) and C=floor(A·2^s/Z). Since 66^29<2^176,
for x=F_{m+k}(r) one has

    0 ≤ Ax/Z − Cx/2^s < 1/Z.

The two ceilings coincide even on an exact integer, by the
minimum positive fractional part 1/Z. For inactive lanes set x=0.
The biased integer Cx+2^s−1 is strictly below 2^(s+282)
by the ceiling bound. In particular s+282≤1536.

Split the rate indices into three lists by residue t modulo 3.
For each list put X = Σ_j x_{3j+t}·2^(1536j) and
E = Σ_j 2^(1536j), using only existing indices. Compute

    Y_t = ((CX + (2^s−1)E) >> s) AND ((2^282−1)E)
    V   = Y_0 OR (Y_1 << 512) OR (Y_2 << 1024).

No carries cross the 1536-bit fields. The right shift cannot
pollute the retained bits because of the bound on s. The three
masks after displacement occupy distinct 512-bit fields. Thus V
is the exact ceiling vector in original rate order with zeros
outside the interval. Combine the intervals by OR since only
one is active per rate. Every residue subsequence is increasing,
so each active interval still needs just two endpoints per list.

## One maximum and sum traversal

Use the guarded maximum formula of InteriorLoadBound §4 with
512-bit spacing and guard bit 511 for the compact V. In the
main walk preserve exact-gap lookup for i=0. For i>0 process
descending lows and consume each eligible gap once. At each row
the lane for r equals the maximum over the consumed prefix
because the masked comparison is independent in each lane.
This is the same induction as adv, now simultaneous for 20 rates.
For the extra part use the menu keys and aggregated weights of
RetainedFrontExtra. Keep each group maximum separate until its
own weights are applied.

Require the total weight at each i in the main walk and across
the extra aggregates separately to be <2^226. This can be checked
once, independently of rates. I summed all coefficients in the
literal BinsData0…33 at 9b5586cc3. The maximum total had 226
bits and the maximum across i≤29 had 222 bits. The total of
the decimal al leaf weights in RetainedFrontAgg0…3 was
30728856099. The kernel must check the actual traversed weights.
Nonnegativity then bounds every partial sum by 2^(282+226),
below the guard bit. Multiply by each scalar weight and add
as ordinary packed naturals. This proves no carry even at
intermediate sums. It also avoids a separate width-zero walk.

Extract the lanes before dividing the sums. For each rate and
i,h,column retain the old ceiling at denominator 91·26^i,
separately for main and extra. Accumulate i, add the columns
at fixed h before the maximum over h and keep the exact first
index 5−j. Use the existing cover inequality for extra. Partition
long proofs by i or whole keys and sum their unrounded outputs
before division. Never assume that a different group cover has
the same maximum or that a split ceiling is additive.

## Arithmetic pilot and trade

I took the literal gaps in RetainedFrontGaps with m>5 or g>36,
c=4g−72−4η, and all keyC menus from RetainedFrontMenus. There
were 2569 distinct main triples, 9878 menu occurrences and 2800
distinct triples in the union before feasibility filtering.
Grouping the 20 rates by the scalar loop's actual k gave 4148
nonempty groups over feasible triples. For i in {0,1,6,7,19,29}
and every 0≤l≤k I compared V with 20 scalar exact ceilings,
including inactive zeros. All 235632 vectors matched, maximum
scalar bit length 225 and maximum s=997. This tests the two-width
arithmetic only. No final walk, replay or timing was measured.

| Scope | Direction | Δ μG | Δ CPU s | Δ source B | Risk |
|---|---|---:|---:|---:|---|
| G2 shared front rate work | spend | 0 | −2600 | +90000 | high |

In HeavySchedule2752 the per-rate part alone is charged twice
at 20·(125+70) seconds per pass. Model a one-third reduction on
that part, keeping all common work. Allow 90000 B for the added
proofs, with no subtraction for removed literals. A single pass
would halve the estimated saving. The extra proof budget buys
parallel arithmetic within a single kernel computation. Treat
the G4.1 MainR30 packed-sum flag as overlapping. Do not subtract
again from G4 or a G2 alternative already sharing rates. First
pilot the main calculation at one i with the 20 outputs, measuring
both passes and peak memory against the same scalar inputs.
