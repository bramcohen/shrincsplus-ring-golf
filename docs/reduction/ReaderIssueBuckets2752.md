# R3 — first-pass supply with indexed root children

The nonshort hypothesis of [ReaderFirstPass](ReaderFirstPass2752.md)
needs an extra test for SignerLog. At depth one the indexed append
takes Miss on the 256th unequal comparison, before insertion.
Distinct stored values alone permit 257 entries with one tag.
See the append step of [AtRequestTraversal](SignLogAtRequestTraversal2752.md).
This affects the deterministic implication even if the row is
sampled only to prove a probability bound.

## 1. Reference lists and the additional event

Use the lists of [LocalRows §§1–3](Uniform2754WorkerThreeLocalRows.md)
at their **original** lengths. The capacities changed by
[the log layout](scripts/fs_owner_layout.py) compare as follows,
in root-first order.

| Search | Reference | Installed |
|---|---|---|
| Owner | 722181,9667,2319,1183 | 1150000,12250,2640,1250 |
| HT0 | 898520,10611,2430 | 1100000,11800,2540 |
| HT1 | 1090041,9270 | same |
| HT2 | 1328199,10988 | same |

All unlisted lower levels keep their capacities. The matching
moduli and packet operands are unchanged. For each of the two
reference root-child lists add to short the event that some tag
occurs at least 257 times. Stop also on the old shortage or repeat.
All these decisions use the nondraw block. Keep the original
judge embedding restricted to the strengthened nonshort proof.
The output order below explains why larger physical capacities do
not change this embedding.

## 2. Price of the extra test

Work on the independent prospective words of LocalRows §2. Up to
the first repetition the demanded list values agree with those
words by fresh addressing. Test the *entire* prospective list,
without conditioning on no repetition, enough matches or the
absence of an earlier stop. For n entries and root modulus d each
tag uses the low 120 bits modulo d. Couple to uniform residues by
redrawing the incomplete final interval. The two lists together
have discrepancy at most 2nd/2^120 < 2^−98, since 2nd < 2^22.
This estimate only needs the marginal coupling for these lists.

For a uniform list and fixed tag the ratio of consecutive binomial
masses at t≥257 is (n−t)/((t+1)(d−1)), at most (n−257)/A with
A=258(d−1)>n−257. Sum the geometric majorant and take the union
over both sides and all d tags. The following exact integer tests
give an upper bound of 2^−v for that union.

    2^v · 2d · choose(n,257) · (d−1)^(n−257) · A
       < d^n · (A−n+257).

| Row | n | d | v | Shifted left and right bit lengths |
|---|---:|---:|---:|---|
| Owner | 9667 | 128 | 191 | 67683,67684 |
| HT0 | 10611 | 124 | 159 | 73806,73806 |
| HT1 | 9270 | 78 | 85 | 58279,58280 |
| HT2 | 10988 | 90 | 79 | 71346,71347 |

Use natural subtraction A−(n−257). For small proof terms compute
choose by 257 successive exact divisions, checking
(i+1)cᵢ₊₁=(n−i)cᵢ from c₀=1. Powers use repeated squaring.
I checked the four integer inequalities directly.

For the owner add 2^−191+2^−98 to LocalRows' 39·1023/2^46+2^−91.
This still fits 39/2^36. For HT let e=41,46,52 respectively.
Use [any_short_le](../../src/Uniform2752JoinTails.lean) **before**
the weakening in Cover.priced_le. Against 2^(8−e) the spare
numerator at denominator 2^(e+10) is 262144−255·1023=1279.
This exceeds the amount needed for 2^−87+2^−98+2^−79 even at
e=52. Keep the repeat contribution in the separate 2^−86.
Thus all four loss fields remain unchanged. Putting the overflow
in Cover.other would not be justified by this calculation.
The extra cost is zero µG.

## 3. Prefix induction on the installed traversal

For every nonroot node prove by height that requests for its first
r reference outputs, r at most its reference length, return those
outputs in order, with no Miss. Preserve actual frame offsets
relative to the installed starts. In particular a reference cap
never determines a physical pointer. A new request is made only
below the reference cap, hence below LIMIT.

At HT tips use nonce (END−START)/32 and the indexed triple, with
the second full-word link at the two double layers. At an owner
maintain for each cache index that its live flag implies the full
endpoint and links of the reference computation. A fresh quarter
uses the normalized zero pair and its nonce then seven unary
steps. A fresh half obtains both quarters by this invariant and
likewise completes its eight steps. Set live only after storing.
Hits preserve the endpoint by determinism, and the 8192-byte
owner regions are disjoint. The first 25,17,15 half entries and
616,274,211 tip entries respectively therefore agree by induction
on the order of menu requests. This also covers arbitrary pauses
between requests. Capture changes no input to another call.

At an internal node before half-step 2j+b the child counts are
(j,j) or (j+1,j) for b=0 or 1. Demand one new left or right entry
respectively. By height induction it is the reference entry.
The opposite prefix now has length j+b. Enumerate it in order.
For ordinary levels the comparison cursor advances by 32 before
suspension. At the root, maintain for every tag the increasing
subsequence of that prefix with that tag. Append follows links to
the null tail. A pending insertion has at most 255 previous entries
in its tag by §1, and no equal pair by the repetition test.
Thus neither append stop occurs. At lookup the head or saved link
cell enumerates precisely the matching partners in the same order
as filtering the full opposite prefix. Saving slot+28 before
the callback resumes at the next partner. The opposite prefix
does not grow during this scan. At exhaustion clear CUR and
advance STEP. This proves the counts for the next half-step.

These successive strips partition the reference square by max
index, left supplier first for unequal indices with larger left
index. Every prescribed output appears before the square ends by
nonshortness. Thus no request beyond a reference length is needed.
At lower appends no twin is encountered, preserving x26=0. The
root offers the reference pairs with no intervening extra offer.

## 4. The two issue fields

Use the saved controls and frame disjointness of ReaderFirstPass §5.
For each provided reply put x=hWotsX, n=nHtx and c=carryT at this
layer. By [judgeAll_ok_iff and judgeAll_bad_iff](../../src/Uniform2752Judge.lean)
the gate is x<K_HIT_144·c·n and (x div n) mod c equals the incoming
carry. Failure skips. On the gate the rank x mod n lies in the
word count. At each unranking column subtract preceding bucket
sizes, keeping the residual below the chosen suffix count. The
count recurrence partitions the old interval, so the chosen digit
and residual are unique. The installed tables and division
identities of [UpperInputs §§4–5](Uniform2754WorkerThreeUpperInputs.md)
therefore give the same word. The screened case accepts and the
other increments PAD. The changed four branch now goes to Miss.

Induct on the remaining **reference** offers and maintain PAD plus
remaining refusals equal to 14. False exhausted excludes either
empty counter. On skip or refusal it implies false on the tail,
excluding refusal fourteen and exhaustion of the reference offers.
The physical offer counter is at least the reference remainder
after each decrement. The saved cursor from §3 supplies the next
pair. Acceptance returns one before testing for another offer.
This induction proves a finite return without a global clock bound.

For [UpperFacts.issue](../../src/Uniform2752MaskFirstFacts.lean)
take any alleged completed zero witness at (e,v). Its data match
the supplied address, nondraw list and carry. The preceding proof
forces a one on that very invocation. Disabled rows have no such
witness. For OwnerFacts.issue, installation projects to v and the
incoming carry is unchanged by higher-set disjointness. Start the
isolated fresh-cache zero-base computation directly. Its first exit
is the one just proved. This uses the R1 identification of actual
row data and the original R2 list bounds. If R2 already includes
this bucket test, charge it only once.
