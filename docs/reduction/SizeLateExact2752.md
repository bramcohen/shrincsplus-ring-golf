# Screening the direct recurrence at load 28

## Approach

The existing lowDirect_le has no restriction to low loads.
At k in Fin 3 and i = 27 its premise asks for an upper bound on
lowNum at width 16, 32 or 64 and load 28. Test whether the published
Six.numerator entries already suffice. If so, an exact Lean
computation of those comparisons would allow use of Six.amounts
without changing the assigned ticks. This is a feasibility study
for RP-2. It adds no checker.

## Size and cost estimate

Run `python3 -IB docs/reduction/scripts/size_late_reach_2752.py`.
At `fa76a6e26b7d657aceedc67aeb2d9429e30c44dc`, after RS-08,
delete only the edge from Uniform2752LatePort to LateDirectChecked
in the import graph rooted at Uniform2752CertificateReduced.
The measured exclusive closure is 139 modules and 1,967,958 UTF-8
bytes, including 1,509,026 B in 22 frame modules and 45,180 B in
22 ready modules. The low proof still retains LateDirectTables
and LateDirectCodec. This is a raw ceiling. The graph edit would
leave an unsatisfied reference to Six.verified.

For a dense memoize page there are two flags, three ages, eight
tag patterns and four nonnegative coordinates summing to at most
n. Introducing a slack coordinate gives binomial(n+4,4) possibilities.
Add 2(n+1) pooled slots. With ideal sharing there are nine common
pages and two more per width, counting blocks zero and one. The
resulting slot counts below are calculated by the script.

| Load | One page | Dense schedule | Estimated restricted schedule |
|---|---:|---:|---:|
| 6 | 10,094 | 151,410 | 41,472 |
| 28 | 1,726,138 | 25,892,070 | 169,392 |
| 7 through 28 combined | | 170,561,490 | 2,914,548 |

The estimated dense load-28 cost is about 171 times load 6 by
slot count alone. This model omits larger integer arithmetic
and assumes full materialization and sharing. Kernel reduction may
skip cells or revisit them. This ratio is neither a heartbeat
measurement nor a bound on kernel time or memory.

## Worked argument for the restricted estimate

Use the opening total without caching block zero. Write j for k+x
after a move. On block one the opening has y=z=0 and only the first
tag varies. There are at most min(10,j)+1 choices of the output k
before pooling. The opening depth is fixed by j. Count both flags,
two first tags, and all pooled cells. On later blocks use the
following shapes suggested by depth and moved in LateDirectJumpRun.

* At age one, j is at most 10. The y coordinate vanishes and z is
  a multiple of four capped at n-j. Count zero and at most
  ceil((n-j)/4) further values. Only the first tag varies.
* At age two, j is at most five and j+y at most nine. Now z is
  capped at n-j-y and the first two tags can vary.
* At age three, j is at most five and j+y+z at most nine. Count
  all pairs y,z satisfying the remaining limit and all eight tags.

Multiply by j+1 ways to split j, both flags, and the indicated
tag counts, then add the pooled slots. These shapes estimate
storage. No Lean proof of coverage or cost is asserted.

## Numerical screen

Run `python3 -IB docs/reduction/scripts/size_late_exact_2752.py`.
At source `2a3215ed5da29177fb4c67402fa3bcd2501de380`, extract the
hexadecimal leaves of LateDirectTables and LateDirectLevelData in
their tree order. The decoder uses 28-bit headers with 5-bit start
and length, 21-bit rate codes, 15-bit level offsets and 23-bit level
codes. Check that an outgoing index never exceeds its degree.

As a control, use the original rounded high-load calculation in
late_direct_six with the terminal pool rounding of late_direct_rounded_pool.
Require all three integer numerators to match the last entries of
LateDirectSixFees, before converting them to ticks. This detects
errors that a comparison of rounded ticks alone could miss.

For the experiment, use Uniform2754WorkerThreeLateSat.advance on
the same banks, without rounding and lifting intermediate witnesses
or compressing terminal invoices. Keep the recurrence's own upward
rounding and the existing mass bound. Evaluate blocks 10 through 2
once at width 16, then blocks 1 and 0 separately for each width.
The opening sum weights state k by binomial(28,k) times
(width-1)^(28-k). Convert using the existing exact rational weights
and the directFee denominator, rounding only the final fee up to
a whole tick.

Python measured 88,659 distinct requested page entries, including
630 pooled entries. The rounded reference visited 30,173 fine
states. Comparing numerators before converting them to fees gives
margins of 131,940, 79,261 and 67,090 parts per million, rounded
down in width order. Agreement of the control does not establish
equality of the Python model with Lean lowNum. That equality and
the actual kernel resource use are gaps.

Measured exact rational fees, rounded up to whole ticks, are below.

| Width | Reference and Six.ticks | Python model | Difference |
|---|---:|---:|---:|
| 16 | 6,101,504 | 5,296,470 | 805,034 |
| 32 | 2,780,003 | 2,559,655 | 220,348 |
| 64 | 25,968 | 24,225 | 1,743 |

These comparisons only screen the load-28 case. The proposed route
targets zero extra μG at the existing ceilings. No slack is booked.

## Rounding at every page

Run `python3 -IB docs/reduction/scripts/size_late_precision_2752.py`
at the same pin. This is a separate feasibility estimate. Divide
each modeled page result by unitSize n after the original rounding.
For this positive integer x take d = max(0, bitLength(x−1)−8)
and v = 1 + floor((x−1)/2^d). Replace the result by
unitSize n times v times 2^d before the next step. This is an
upper approximation because (v−1)2^d < x ≤ v2^d. The continuation
uses only nonnegative coefficients, including the high tail
evaluated as a sum. Thus each subsequent rounding propagates an
upper value in the Python model.

Measured by summing the separately rounded fee differences across
the 66 loads and widths, the new prices leave 34984689 ticks in
aggregate. Seven rows exceed the former ceilings. The overruns
below are measured in ticks. A dash denotes no overrun.

| Load | Width 16 | Width 32 | Width 64 |
|---|---:|---:|---:|
| 14 | 200410 | 45177 | 397 |
| 15 | – | 28601 | 381 |
| 16 | – | – | 147 |
| 17 | – | – | 21 |

Replacing the 66 entries of Six.ticks and leaving the lower loads
unchanged gives 723140559 − 34984689 = 688155870 ticks. The
hypothetical proof would apply pooled_le to these new prices.
It cannot use the old pointwise statement. This spends no joint
room. No margin is credited outside this scenario.

Measured across these loads, 1413618 distinct cache keys returned
16541 distinct (d,v) pairs, including 19096 visits with quotient
one. A visit here counts a cache miss. The maximum d is 239 and
v is in 1 through 256, with v at least 129 for d positive. Thus
128d + v is injective on the realized pairs and fits 15 bits.
Storing every visited value separately at this width would take
an estimated 2650534 binary bytes or 3313170 ASCII bytes at five
characters per 32 bits, even before indexing. This exceeds the
entire LateDirectChecked source cut. A useful route must avoid
storing all states, for example by recomputing intermediate pages.
No kernel timing or packed saving follows from the trial. Agreement
with Lean, the per-row bounds and the aggregate proof remain gaps.

## Fewer slots for the shared upper comparison

Start with g6r7's [candidate domains](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ebcf162b3e9e9d642b17a1135cd15b33540b0840/docs/reduction/LateShapeBounds2752.md)
and use the explicit spanInvPage from Uniform2752LateDirectLow.
This is a separate kernel estimate for RP-2. The proposed
identifications preserve the values on these pages. They need
no extra fee budget if proved. They do not apply to arbitrary
user-supplied invoice functions.

Run `python3 -IB docs/reduction/scripts/size_late_tags_2752.py`.
The replay measures candidate counts by enumerating the analytic
domains, including all three openings and page-one tables, sharing
the suffix from page two. A page-one state has only the first
tag free. The first column reproduces the domain in the linked
note. The final column also includes age and invoice sharing.

| Load | Original slots | Erased tags | All identifications |
|---|---:|---:|---:|
| 28 | 132705 | 106281 | 95871 |
| 7 through 28 | 2194593 | 1754993 | 1577385 |

These are bounds on the proposed directory size, not measured
kernel time, space or live cache entries. The separate rounded
experiment above follows only positive terms in a particular
Python evaluation. Its count is not the domain of this table.

### Tag erasure

Replace a tag by zero under the conditions below. Work at a page
b from 1 through 10. Write j for the next branch index, so k ≤ j.
The tail depends on k, not on the tags. The fine coefficients in
Sat.rates never use tx. They use ty only through a cohort of size
y. The invoice before page eight is zero. After that it uses only
the base when Numeric.eligible fails, namely unless the age is
three, k ≤ 3, x ≤ 5 and k+x+y+z ≤ 8.

For an eligible invoice, grid reads ty in a chunk of length y.
Span.piece uses badge tx on x positions. It also uses the sum
of badge ty and badge tz on at most y+z positions. These facts
follow by expanding grid, Ends.kept, Ends.price and Span.part.
In particular y = 0 alone is insufficient to erase ty.

* Erase ty when y = 0 and at least one of b ≤ 7, z = 0 or
  ineligibility holds. This preserves the local invoice by the
  preceding formulas. The move cannot pass ty to the last tag
  because rem = min(y,n−x−j) is zero. The other shifts drop ty.
* Erase tx when k > 5 or k+x+y ≥ 10. The invoice is ineligible
  and every fine successor has depth one since b is positive
  and j ≥ k. The old tags are discarded.
* Also erase tx when x = 0 and at least one of b ≤ 6, y = 0,
  b = 10 or k+y ≥ 9 holds. The current invoice is unchanged
  because tx acts on zero positions. There is no continuation
  at page ten. Depth one drops tx and depth two passes it to ty
  on an age-two state with new y = 0. At depth three the new y
  is again zero, the new z is min(y,n−j) and the new ty is tx.
  If b ≤ 6 the successor is before the invoice stages. If y = 0
  then the new z is zero. If k+y ≥ 9 then j+min(y,n−j) ≥ 9,
  since n ≥ k+y. The successor invoice is then ineligible.
  In all cases the preceding ty erasure applies.

### Age and terminal sharing

Where both states occur at pages three through nine, identify age
three with age two at identical k,x,y,z,tx,ty when z = 0 or tz = 2,
provided the age-three invoice is zero or uses only the base.
Here zero means the invoice stage has not begun. The age-two
cohort at z uses tag 2, agreeing with the age-three cohort when
it is nonempty under this condition. Both ages give depth one
or three with the same test. In depth one both use x+y, and in
depth three both apply move. Neither passes the previous tz.

At page ten every ineligible state has exactly the same charge
as the base indexed by flag, k and x+y+z. The pool at k uses
the same base with last index n−k. Use one key per such triple,
keeping eligible fine states separately. This is valid because
advance at page ten ignores its continuation.

The replay compares invoice arguments, rate parameters and
successors after erasure for the merged states. For j ≤ 10 it
checks all fine outgoing counts through j. The new first tag and
flag are common to both sides, and erasure decisions do not
inspect their values. Depth-one shifts compare only the new last
count since all other fields then agree. Larger branches use
the pooled tail. The missing Lean proof must connect these
signatures to actual coefficients, preserve the domain of all
positive terms and justify pulling a representative value back
to every occurrence. No independent byte saving is claimed.

### Storing selected stages

Use one set of stored stages for all loads. Recompute the opening
at stage zero and take stage eleven as zero. If at most g consecutive
intermediate stages are recomputed, consecutive stored stages
(including these boundaries) differ by at most g+1. Minimize total
stored slots by adding each stage's count to the minimum cost at
the preceding g+1 possible boundaries. Every schedule ends in one
of those transitions. For comparison the last column minimizes
the cost separately at each load, then sums.

The replay measures the analytic slot counts below. Estimated
text bytes assume 15 bits per value and five characters per 32
bits, with a single final padding. The measured 15-bit fit on
visited values does not establish that every extra state fits.
Unreachable positions might be filled with a default only after
proving they are unused. The byte estimates exclude the index,
source framing, invoice data and proof code.

| g | Stored stages | Common slots | Estimated text B | Separate slots |
|---:|---|---:|---:|---:|
| 0 | 1 through 10 | 1576164 | 3694135 | 1576164 |
| 1 | 2,4,6,8,10 | 735000 | 1722660 | 734994 |
| 2 | 2,5,8 | 453884 | 1063795 | 453884 |
| 3 | 2,6,10 | 316372 | 741500 | 315694 |

The two-stage gap gives identical common and separate counts.
Relative to the 1981572 R4 bytes at the direct-only cut in
SizeProviderOverlap2752 this leaves at most 917777 bytes in that
comparison before replacement overhead. The existing packed cut
could be smaller. This is a screening comparison across pins.
No saving is booked. For g = 2, a local comparison at a stored
stage can require three advances in depth, with each successor
lookup potentially expanding another sum. A practical estimate
must account for reuse of computed successors, coefficient
construction and mandatory rounding after each advance.

### Cost of expanding skipped fine stages

Run `python3 -IB docs/reduction/scripts/size_late_work_2752.py`.
For this second comparison keep every pooled value, including at
stage ten, and compute the stage-ten fine invoice on demand. This
changes the preceding storage convention. Select a common subset
of fine stages 1 through 9. For each stored state check its local
comparison once. Evaluate all skipped fine continuations afresh,
without sharing between calls. Use the grouped low terms from the
[shaped comparison](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2998393079347041c09e0706ef5d7903e4d90621/docs/reduction/LateShapedUpperCertificate2752.md).

Let W(k,x,d) count a loose upper bound on grouped low multiplications
from a fine argument with d advances to the next stored boundary
or the terminal invoice. Set W(k,x,0) = 0. For positive d use

    4 sum_{j=k..min(10,n−x)} sum_{s=0..j} (1 + W(s,j−s,d−1)).

Here the low range after the opening is cut at 10, and the rate
list length is n−k−x. The multiplier four allows both flags and
both tag classes. Positive transitions have s ≤ j and set the
new x to j−s. At the opening all cohorts are empty and the old
rate is zero. Only j = k remains, with no fine continuation when
s > 10. Sum over the three widths there. This bound ignores all
other support zeros. Count only low multiplications after grouping,
excluding coefficient formation, high costs, invoices and rounding.

The following bounds are calculated by enumerating all 512
subsets and measuring the least such bound under each illustrative
storage allowance. Estimated text uses the same representation
as above, with 8352 pooled slots in every schedule.

| Allowance B | Fine stages | Estimated text B | Low multiplication bound |
|---:|---|---:|---:|
| 1100000 | 2,5,8 | 1077645 | 2111851844156 |
| 1700000 | 1,2,4,6,8 | 1564445 | 30275680668 |
| 4000000 | 1 through 9 | 3468075 | 347967260 |

With every stage shared, load 28 alone accounts for 22620172
grouped low multiplications in this bound. The large numbers
for skipped stages are upper bounds, not evidence that that many
operations must execute. They do show why a storage estimate
alone cannot establish feasibility. A more useful next comparison
would materialize the skipped stages once per load in working
memory and use a proven lookup representation for the next step.

### Working storage with reuse

An alternative is to carry no page literals and compute all stages
once per load. Materialize stage ten, then for b descending from
nine to two build stage b using only the still-live stage b+1.
Complete the entire new page before discarding the old one.
Keep stage two while building stage one separately for each width.
Sum the corresponding opening immediately, then release that
width's page. The recurrence refers only to the next stage, so
this scheduling does not change a mathematical value.

The same replay computes the largest adjacent-page sum on this
schedule. It is 28160 slots, at load 28 and stages eight and nine.
Assuming two bytes per quantized entry gives 56320 payload bytes.
Assuming 32 bytes per quotient instead gives 901120 payload bytes.
These are estimated buffers for values alone. Neither width has
been proved sufficient on the whole domain. The mathematical
comparison can use natural numbers without a width restriction.

Under ideal reuse the grouped low multiplication bound is the
all-stages figure above while the source need not store the
intermediate page values. This would still need the rate and
invoice inputs. The off-domain recursive default in the comparison
proof cannot be retained in a runtime closure if it keeps previous
pages alive. As in the linked domain proposal, use a separate
finite lookup with a closed default and prove agreement on every
positive branch. The Lean kernel may retain reduced expressions,
allocate array nodes and repeat evaluations. A two-page schedule
does not bound its RSS or establish its runtime.

## Reusing child sums before applying the rate coefficients

Run `python3 -IB docs/reduction/scripts/size_late_children_2752.py`.
This paper option for RP-2 leaves the order of Sat.low intact.
Share the values returned by applyPacked across different incoming
rate lists. It is compatible with Cedar's reuse of the coefficient
triangle for equal rate lists. There is no change to prices or
new source saving credited here.

### Estimates

The following counts are measured by enumerating the preceding
age and tag quotient and reading LateDirectTables at the original
pin 2a3215ed5da29177fb4c67402fa3bcd2501de380. They estimate scalar
products, not kernel instructions. Include stages 1 through 9, the
three widths at stage one and just width 16 thereafter. Exclude
stage zero, the terminal invoice, high terms, adding, rounding,
rate triangle construction, common scaling factors and indexing.
The all-load count covers 1471360 fine states including input flags.

| Products counted | Load 28 | Loads 7 through 28 |
| --- | ---: | ---: |
| Nonzero bank entries per visit without reuse | 81391747 | 1227631193 |
| Bank entries with exact child keys | 1376831 | 20144654 |
| Bank entries with padded keys | 1661390 | 25558359 |
| Rate applications, skipping empty bank rows | 3515327 | 53864183 |
| Bank products with padded keys and six channels | 6003108 | 94246524 |
| Rate applications including every split | 4572908 | 70510166 |

The exact-key and padded estimates with measured bank support
are 74008837 and 79422542 products respectively. Using every
channel and split in the padded comparison gives 164756690.
The earlier grouped estimate has 347914328 application terms
before accounting for coefficient formation, after removing
52932 opening terms. The estimates use different orders and
operand sizes. Their ratios are not predictions of speedup.

### Key and calculation

Fix n, stage b, width u, input flag i and count k. Write d for
total degree e+l and j for k+d. For each j through min(10,n−x),
tabulate a vector indexed by e from zero to d. Its entry is

    applyPacked A 0 28 k d i (next n b Q age w j) e.

Here A and the next page Q remain fixed during the table build.
Use the original rate triangle and bump factor in compact for
each incoming window. The product triangle vanishes above its
list length n−k−x. There is no rounding at this factoring step.

For fixed j, key the vector by depth, the two shifted counts
after j−s, and the last two shifted tags. At depth one these
counts are zero and the capped up4 of x plus the old z at age
one or x plus the old y otherwise. Both tags are zero. At depth
two they are x and the capped up4 of z, with tags tx and zero.
At depth three they are x and min(y,n−x−j), with tags tx and
either ty or zero according as the latter count is positive
or zero. The script encodes the two tags by 3 times the first
plus 9 times the second. This is injective for tags zero and two.

Equal keys therefore give the same next function. For s above
ten both functions use the pool. Otherwise the other fields
are s, j−s and Badges.raise a, identical for each outgoing
argument. Thus all e entries agree by congruence, independently
of the incoming rate list and the invoice. The result would
also hold for an arbitrary total next page. The reduction to
the smaller set of input states still needs the earlier proof
about the specific invoice.

For each fixed tuple including j let m count visits, a count
distinct keys and h count padded keys. Decode all d+1 bank rows.
Let q be their combined number of nonzero terms and r the number
of nonempty rows. The three support counts are m q, a q and h q.
After reuse there are at most m r rate applications. A bound
independent of bank support replaces q by 6(j+1)(d+1) and r
by d+1. The six channels are the two outgoing flags times three
badges. Using the smaller support figures requires the aggregated
bank interpretation with the two raised tags.

### Padded table and working storage

At depth one allocate the distinct values min(n−j,4r) for
r from zero through the ceiling of (n−j)/4. At other depths
j ≤ 5 and x ≤ min(n,9)−j. Allocate the same capped list for
depth two with n−j−x remaining. Omit depth two on page one
since age one there implies k+x ≥ 10. For depth three use the
interval zero through min(n,9)−j−x, restricted to zero on page
one. Include both tx choices at depths two and three and both
ty choices at depth three if the last count is positive. The
replay checks membership for every visit. Unused lookups need
a total extension, for example zero outside the domain. Extra
entries must not create obligations for unreachable states.

Measured maximum number of vector entries per input flag and
width is 656 for one (k,j), 3492 for a fixed k and 9072 per
page. With padding these are 808, 4318 and 11166. Keep one k
at a time to finish each incoming state without spilling its
partial sum. The largest measured bit lengths of the bank row
sums for families one through five are 154, 165, 166, 196 and
201. Under the earlier eight-bit model, remove the common
unitSize from each successor. If every successor quotient is
at most 2^247, the unscaled child sum is below 2^448 by positivity.
Restore the common factor before upward division. This requires
proving the bound on every accessed quotient, including any
extension. A dense 56-byte value layout would use an estimated
241808 bytes at fixed k or 625296 bytes for the whole padded
page. These exclude the two value pages, indices and object
overhead. Kernel reuse, the scaled representation, the lookup
proof and the cost of constructing the triangles remain gaps.

## Building the rate triangle once per suffix

Run `python3 -IB docs/reduction/scripts/size_late_triangles_2752.py`.
The child table above takes a separate rate triangle as input.
Equal rate lists give the same triangle, even across input flags.
At fixed load, stage, width and k, consume the list from its end.
The common old-rate runs come first in this order. Use the
prefix tree of these reversed lists and keep the triangle at a
branch point while processing all its children. The estimate
assumes grouped traversal, without a serialized index. A repeated
terminal list is processed once and may itself have children.

### Worked update

Let h = 10−k, w be a positive digit width and B = 2^w. Choose w
as the maximum bit length of the product of (1+a+b) over all
complete rate lists in the group, using (a,b) for a rate pair.
Each partial product is at most the corresponding full product.
The formal polynomial is the product of (1+aX+bY). Its coefficients
are nonnegative, and their sum is its value at X = Y = 1, below B.

Store degree d and X count e in slot (h+1)d+e for d through h.
To extend a node P by (a,b), compute

    (P + B^(h+1) (b + a B) P) mod B^((h+1)^2).

Start with 1. The two shifted copies raise total degree once
and increase e by zero and one respectively. A retained degree
has e at most h, so the slots are distinct. All terms above the
cut begin at or beyond the modulus. No carry can enter a kept
slot by the bound on the coefficient sum. This proves the update
by induction. Processing from the back leaves the polynomial
unchanged by commutativity. Equating these coefficients with
the digits at slot n d e of Packed.packed requires the same
polynomial evaluated at X = base L and Y = (base L)^(n+1).
That encoding also has distinct slots since the list has length
at most n and its base exceeds the sum of coefficients. This
bridge, the schedule and the storage bounds still need Lean proofs.

### Measured counts and limits

Using the same stages and widths as the child table, the replay
checks every packed result against the scalar triangle in original
order, including zero padding. Measured across loads 7 through 28
there are 405970 distinct lists counted separately per group,
625119 nonempty suffix nodes and 19067552 terminal coefficient
digits. Load 28 accounts for 25395 lists, 50201 nodes and 1244075
digits. This is a comparison on the generated rate lists and
depends on the shaped domain. It does not validate the bank.

For one node of length m put c = min(m,h). Each nonzero component
of its rate pair requires at most c(c+1)/2 scalar terms to update
all retained coefficients. The measured total on this schedule
is 34798160, split into 522400 by one, 23382665 by other powers
of two and 10893095 by other integers. The packed alternative
uses one large multiplication per node before shifts and masking.
Split that multiplication into two scaled copies instead and the
nonzero components comprise 729390 powers of two including one
and 337635 other integers. Their operand lengths matter.

The maximum measured digit width is 309 bits. The largest
reserved packed word has 37389 bits. A depth-first traversal
holding one fixed-width result per prefix, including the root,
reserves at most 1084281 bits by summing these capacities along
a path. This is an estimated 135536 bytes with end padding only.
It excludes temporary products, tree construction, bucket indices
and the child tables. To form triangles only once across both
input flags, keep both sets of child results for a fixed k.
The separate 241808-byte estimate then doubles. Alternatively
traverse the same tree twice and keep one flag's child results.

The proposed traversal would consume the coefficients for each
terminal list immediately. The Python cross-check retains the
whole group for comparison. No fast lookup theorem, Lean runtime
measurement or additive source saving follows from these counts.
