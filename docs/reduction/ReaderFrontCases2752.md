# Reuse the recorded front entries in the bound table

Evidence for 3.2.3.1.1 through 3.2.3.1.2 and trade W19.18.
The comparison is exact on all 612 cases. In particular, there
is no positive slack in the stored front for upward rounding
of any of the 4284 resulting fields.

## Domain and equality check

At ab44c1498, FirstCover.fourth 1 29 is true. By
MiddleBand.endpoints the endpoints are 1,2,3,4,5,8,13,20,33.
For j below 36, supported admits false at every j and true
exactly when 4 ≤ j, by reducing 7−1 ≤ j+2. Let p be the
dated row word for e,j,b. Define

    r = ceil(max { (p >> (16*s)) mod 65536 | j < s ≤ j+w } / 32)
    w = if b then 2 else 9
    f = min(2, 5−j)

with natural subtraction. The max formula follows from firstWindow
by induction in w, adjoining the entry at j+w+1 in the step.
The zero initial value does not change a maximum over a nonempty
list of naturals. Hence r is Recorded.firstRate.

For false, the 324 cases give 38 distinct (r,f) pairs over
exactly the 20 rates in RetainedFrontBound at 3ebc95883. For
each pair the same recorded front word is used at every
occurrence. For true, all 288 cases have f ≤ 1, and the
21 distinct (r,f) pairs use the word whose seven fields are

    [0, if f = 0 then x else 0, x*(2−f), 0, 0, 0, 0]
    x = r*(r−1)*(r−2)*2^191.

Indeed 2048^3 = 2^33 divides the scaled numerator, so this is
the exact ceiling. Padding by zeros agrees with getD outside
the list. The pilot checks the packed word directly in both
branches, including equality to all 59 named front constants.

## Retain the full 420-field comparison

Move the front constants needed by both clients into one
dependency-free data section in the original namespace, before
both consumers. This avoids importing the whole tariff proof
into the bound file. Define a table of three words per rate.
On the 38 used pairs refer to the corresponding existing named
constant. On the other 22 use independent literals obtained by
packing the original rowL values. In both cases the word is

    Z = Σ d < 7, v(d) * 2^(225*d).

Check each v(d) below 2^225. In fact all 420 entries have at
most 212 bits. For each d the contribution below d is smaller
than 2^(225*d), by induction adding a digit at most 2^225−1.
The contribution above d is divisible by 2^(225*(d+1)).
Hence (Z >> (225*d)) mod 2^225 equals v(d), exactly the
operation in Raw.read.

Define rowL on the supported rates by mapping t in range 21
to field t mod 7 of word t/7. Use [] elsewhere. For f < 3
and d < 7, t = 7*f+d is in range and Euclidean division
recovers f,d. Thus rowL has the same contents and order as
the original, including the 22 pairs that no tariff reads.
Keep the independent rowB30 through rowB66 decisions against
the walk, rowB_eq and sieve_le. Sharing an answer does not
establish the bound. Its check still compares rowB, computed
from main and extra, to that answer. The consumer must still
check the endpoint and rate routing. For false, rewrite with
rowB_eq at the verified rate and project the selected word.
For true, use the direct three-field formula above.

## Pilot and price

Run scripts/ReaderFrontWalk2752.py followed by
scripts/ReaderFrontCases2752.py. The former now checks the
stored lit, mainTab, litE and rowL for **all twenty rates**
at 3ebc95883. This extends the original rate-30 comparison
at 7fe44e27b without changing its three digests. The latter
reads rowL from that same tree and the tariff and date words
from ab44c1498. It checks all cases and the unused-word budget.
These Python checks are not Lean replay. They give no new
stage or time credit to W19.09. A source count correction for
RetainedFrontSieve2752 at b2173cee2 is that the four Agg files
contain 8034 distinct column/key pairs, not 8032.

The original rowL declaration occupies 23513 B. The additional
22 hexadecimal words need 8604 B including prefixes. Allow 4909 B
for lookup, imports, names, spacing overlap and reorganization,
leaving 10000 B. Budget 5 CPU seconds for the additional projections
in existing launches. Count only when both sets of literals are
in the same submission. Drop the credit if a replacement already
eliminates rowL. In particular a fused W19.09 that omits this
intermediate table cannot also receive this saving.
