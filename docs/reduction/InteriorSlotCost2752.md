# Closed arithmetic for interior band slots at 2,752

## Approach

Keep the exact ticks. Account for 44 slots, including their
charges, and the 36 ten-entry selection vectors. Use a common
straight-line arithmetic function for each slot type. Compare
tariffs once per load and coverage, then feed their coefficient
tuples to this function. No per-band literals for charges,
transport tables or root witnesses are required. Reference code
is in branch bramcohen/opus-h1-band3, files BandTransportCost2752.md,
Uniform2752InteriorBandShardCert0210.lean and
Uniform2752InteriorBandSel0210.lean.

## Estimate before Lean

The frozen plan has 9,704 bands, with exactly 1,589,312
ordinary price calls (8 times the sum of 35−j). There are
6,054 different (u,q,j,e) tuples before considering triple.
The direct allowances and front bounds use triple, so quotienting
by those tuples alone is unsound. Even allowing this optimistic
saving would leave over 43 hours from 25.8 seconds per band.
In a systematic sample of every 109th band 11,348 of 13,264
ordinary input keys (q,c,y) were distinct. The fee's first
two operands matter only by their sum, but this saved no keys.
Column winners occurred at degrees 2, 3 and 4. Dropping a degree
without a check would require an independent dominance proof.

Target 1,000 primitive arithmetic operations per ordinary call,
40,000 for the flag and site arithmetic per band, 25,000 for
transport, 10,000 for terminal and early charges. At an estimated
two microseconds per primitive this gives 0.48 s per average
band or 1.29 h for the 9,704. At four microseconds this is 2.58 h.
These are arithmetic estimates, excluding elaboration, proofs of
tariff normalization, the value computation and the rest of the
build. A literal-slot benchmark must test the estimate before
starting a formalization.

## Math for the proof

Write A = 2^25, U = 32, B = A/U = 2^20. For a nonzero basic
term and the exact augmented rational v (including direct
allowances), the price with transport T is

    (T + ceil(A v) + B − 1) div B.

For each integer z, the result is at most z iff T + A v ≤ B z.
The equivalence uses integrality of T and B z. Zero basic terms
are replaced by zero. The additive constant is common to all
flags and blocks. For a fixed block and site form eight lanes,
one per flag, as in InteriorTransportReuse2752. Use the actual
enabled masks on the newest two donor blocks for the short
triple, and the single-block masks for early terms and the six
long maxima. Multiply each amount by the constant whose lanes
are the mask bits, then add the replicated rounding constant.
Check that the sum of the nonnegative scalar addends is below
the lane radix. A single right shift by 20 and a mask clearing
the high 20 bits of each lane performs all eight divisions.
Zero slots outside the date range before forming the products.
There are at most 13 sites per four-slot block, 143 in all.
Within a block the site at t+9 uses donors only through t−1.
Thus a rolling window adds one new site per slot after the first
and starts afresh every four slots.

The price is a fixed polynomial and four column maxima. Merge
like monomials by adding their coefficients. The fee terms
have at most four variables, with variables 6,7 and at most one
of 0 through 5 present in a term. Precompute the powers through
four of each variable. For each fixed pair of exponents of 6,7
multiply their product by the sum of the remaining pure-power
terms. The grouped polynomial equals the merged fee sum by
distributivity. For column r the remaining degree is at most
4−r in four variables. Evaluate the packed linear combination
with shared monomials. When the four inputs are below UNIT the
existing column bound prevents overflow. Use a guard bit above
each lane and zero padding to the next power of two. The
halving comparison of InteriorTransportReuse2752 computes the
exact maximum. The guard width and coefficients are constants
of the tariff. A common width may be used if each original
bound is checked before repacking.

Let n be the positive integer argument of a degree-r root.
Start z at 2^ceil(bitLength(n)/r). Use a fixed number of steps

    z ← ((r−1) z + n div z^(r−1)) div r.

Test the result and its successor by the two inequalities
(y−1)^r < n ≤ y^r. These characterize the binary-search result
by the invariant lo^r < n ≤ hi^r with initial hi sufficient
and the interval width at least halved up to rounding. If
neither candidate works, use the original search. For n = 0
return 1 and for r = 1 and n positive return n. No convergence
hypothesis is required. A second option is to certify the
maximum of the four roots with a single candidate y. Check
all four upper inequalities at y and at least one strict lower
inequality at y−1, treating the all-zero case separately.

For a terminal height greater than one and positive r put
p = r / UNIT, w = v / p. The recurrence is

    w' = p + 2 p w + w²,   w₀ = 0.

A denominator UNIT^d at step d' becomes UNIT^(2d) at the next
step after initializing w₁ = p. Use shifts for powers of UNIT.
At the end take ceil(COST p w). At height one use the special
ceil(COST p) instead. At r = 0 the original expression returns
zero, including the zero-denominator case under Nat division.

## Kernel cost design

Use fully applied Nat expressions in fixed arities. Avoid lists
of monomials, foldl, getD, zip, array construction and equality
of lists on the hot path. Test an actual tariff on actual flag
vectors, including root checks, donor ceilings and the fee.
Check groups of at most eight flags separately in the probe,
adding the ten outputs at disjoint bit offsets for comparison
with the independent Python reference. Measure the proof check
with asynchronous elaboration disabled. The timing probe only
measures arithmetic. The eventual proof needs equality of each
coordinate and the uncompressed representation.

## Ordinary arithmetic timing

Run `python3 -I -B docs/reduction/scripts/InteriorSlotCost2752.py`
into a temporary Lean file and check it with Lean 4.33.1, -j1.
The 34 declarations cover all 272 ordinary flags of band
(16,21,4,1,false). Each declaration compares the sum of the
eight packed results with the Python sum. This timing checksum
alone would not certify individual outputs. In the probe a
failed root check returns a zero sentinel. The formal version
must use the fallback described above.

The direct Nat version took 620 ms cumulative profiler type
checking, 457 MB peak RSS and 5.16 s for the whole run including
startup and the nine expanded tariff definitions. The same
test with overloaded arithmetic took 1.43 s type checking.
Scaling 620 ms by 1,589,312/272 yields 3,623 seconds, about
1.01 hours, for the ordinary arithmetic alone. Literal y
inputs exclude transport, site evaluation, eligibility,
vector selection, terminal charges and certificate management.
The temporary file is a benchmark only. Do not repeat the
tariff definitions for every band in the aggregate.

## Streaming probe

A single-band timing test can avoid even the donor literals.
Represent a donor by ten 32-bit digits and its six long maxima
by six 48-bit digits. Let the current flag price return ten
digits, then the fee above bit 319. Take the maximum of the
low ten lanes with the packed comparison, checking digits
below 2^31. Keep the eight fees and eight site maxima in order.
For slot t, charge each site using only the earlier donors. In
particular the joint word of site s is a function only of donors
through s−10. This is an acyclic circuit, in which the long words
depend on one donor each and each short partial dot reuses that
donor. A guard reads only the final 36 donors. Use one kernel
check for an aggregate of the 44 slot outputs to test sharing.
The aggregate is only a timing checksum. If the kernel expands
prefixes repeatedly the alternative is to insert cuts after
each block of four slots, supplying the ten preceding donors
at each cut. Those literals would have to be counted in the
source budget. Fix the tariff descriptors and rational rounding
constants before timing the circuit.

### Comparisons and maximum root

Use max(a,b) = (a−b)+b under natural subtraction. The fourth
column has one lane of degree zero. Compute its rounded root
first, take the maximum with the first (linear) root, and retain
that value if its cube covers n₃. Otherwise the third root is
strictly larger, so replace it by that root. Apply the square
test to n₂ last. This removes the other root iterations when
degree four wins. The column computation is still needed to
form each threshold. Across the 204 load and coverage tariffs
the count is at most 58 and the shift at most 157. This leaves
three spare bits in a 160-bit digit and allows halving from 64.

### Streaming all 44 slots

Run `python3 -I -B docs/reduction/scripts/InteriorSlotStream2752.py 1`
to generate the band-zero test. Replace 1 by 15 or 27 for the
other timings. Check the temporary file with Lean 4.33.1 and
-j1. The generated proof compares all 44 results at distinct
offsets of one Nat, without the checksum used during development.
Each slot has 320 donor bits followed by eight 112-bit pairs,
with 17 bits for the maximum (including UNIT), 95 for its fee.
The reference values fit those widths. A formal adaptor still
needs range proofs on the arithmetic side. Early slots use the
positive-site count from basic, since basic zero forces zero and
a positive basic gives a positive rounded price. No selection,
transport or charge literals occur on the computed side.

| j | ordinary flags | kernel | process | peak KiB |
|---|---:|---:|---:|---:|
| 1 | 272 | 853 ms | 6.16 s | 737152 |
| 15 | 160 | 527 ms | 6.18 s | 635104 |
| 27 | 64 | 199 ms | 6.17 s | 553184 |

All use u = 16, q = 21, e = 4, triple false as arithmetic
tests. The third need not be a frozen menu entry. All three
passed. The prior checksum with threshold roots took 740 ms
and 480 ms for the first two. The all-output measurements give
about 1.45 hours by scaling the middle datum by ordinary flags,
or 2.30 hours charging every band the first datum. Neither
extrapolation bounds machine load or different tariffs. These
times cover the 44 slots only. The rounding offsets and tariff
polynomials are specialized in advance. They exclude finish,
value, constructing and proving the shared definitions, and
checking the submission. Generating the whole test source
per band would miss both size and process time limits. Only
the parameterized circuit should be compiled once.

### Finishing the band

For arrivals read lanes 1, 3, 5, 7 at s in the word for
block floor(s/4). For each of eight fronts take the maxima
of the corresponding lanes on the two prescribed subintervals
of [j+1,j+10), using zero for an empty interval. Both subintervals
end before the allowance at lag 10 can apply. The guard has
s = 44, block 11, flags 3 or 7. For each enabled donor at lag
9 through 13 add the corresponding eight-column subdot of JG,
then take one maximum of the sum over all 130 rows. Retain
the usual linear terms and add 3 and 7 times the first two
coordinates at lag 9 respectively. Add the enabled long maxima
from the same table. The guard has the additional 2e term
and can see the direct allowance if j ≥ 25. Round guards and
front maxima up by 32. Append the 176 arrival, 16 front and
two guard values in that order with 16 bits each. Use the
single marked slot's separate 17-bit field only inside the
44 slot records. This adds two packed maxima and no new
ordinary tariff evaluations.

With `--finish`, the kernel checked the 44 slots and all
194 final values together. For j = 1, 15, 27 the profiler
reported 798, 491, 214 ms respectively. The largest peak was
748,960 KiB. The small reversals versus slot-only times reflect
run-to-run variation. Scaling the central measurement by the
ordinary count gives 1.35 hours. The site constant terms and
tariff coefficients are still fixed before timing. The packed
reference Nat is a test oracle only and must be replaced by
feeding the rates directly to their consumer in production.

## Unconditional root and descriptor interface

For any n,k let m be the original rounded bit quotient and
H = 2^m. The binary search maintains a half-open bracket
(lo,hi] containing the target y. A candidate may be used if
0 < y ≤ H, n ≤ y^k and either y = 1 or (y−1)^k < n.
When the midpoint is positive and below y, monotonicity of
Nat powers gives mid^k < n. At mid ≥ y it gives n ≤ mid^k.
The bracket therefore retains y. With f+1 fuel and interval
width at most 2^(f+1), either the search stops at width one or
the new width is at most 2^f. At zero fuel the bracket is a
singleton. This proves equality for any checked candidate,
including n = 0. If k = 0 use the original search. To skip
a root when the running maximum is b, it suffices to require
b > 0 and n ≤ b^k. At each step either hi ≤ b already, or
lo < b. In the latter case a midpoint sent to lo must be
below b. At width one either invariant gives hi ≤ b. Hence
taking the maximum with b preserves b. Use only Nat.add,
Nat.mul and Nat.div in the seven untrusted predictor updates.

For each tariff T compute a descriptor group T once. Preserve
all four columns in order. Replace fee terms and column dot
products only when their normalized monomial representations
match. Use the original expression for any unrecognized case.
For every y the fee, scaled column arguments, donor vector and
charge are then identical. Assemble descOf I by composing group
with I.tariffOf. Keep this function explicit in perF, allowing
a single extensional equality per load. For every supplied
D = descOf I rewrite each price application by price_grouped.
Use the full donor vector at site evaluations, with the
already verified transport substitution perT_eq to restrict
the inputs to the prefix. No rounding or index hypothesis is
imposed on the caller. Keep finishT_eq at the final consumer.

### Four layouts with literal coefficients

The 48 distinct tariffs in InteriorTariffShare2752 have four
ordered key layouts after merging equal fee terms. For fee
lengths 93, 87, 82 and 77 respectively the numbers of tariffs
are 33, 8, 6 and 1. The first has column lengths 29,14,5,1
and the others 27,13,5,1. Each layout stores just coefficients,
counts and shifts in a fixed tuple, padded with zero as needed.
Enumerate in the order of the merged fee list, then in column
order with count and shift before each coefficient list.
Expand by restoring the fixed keys. To recognize a tariff, read
its coefficients in that order and compare the expansion with
the supplied tariff, testing each column as a triple. On failure
use a literal copy of the tariff in the original evaluator.
Equality of expansions, rather than a statistical invariant of
the 48 examples, is sufficient for the substitution theorem.

Compute the fee and each packed column value by an unrolled
left fold. For the proof keep the literal leading 1 of prodAt
and the leading 0 of the accumulator. Thus the expression is
definitionally the original fold, with shared scalar operands.
A column sum z, count n and shift w need no bit-size hypothesis
if the maximum is taken by n iterations of

    m ← max(m, z mod 2^w),    z ← z div 2^w.

Induct on n or append a last digit, using iterated division
by powers of two to recover digit i. This exact form is also
a fallback for coefficients at arbitrary input sizes. Take
the maximum root in the order 4, 1, 3, 2, using raiseRoot
for the last three. Associativity and commutativity of maximum
recover the reference order. The same literal descriptor is
valid for all calls at a fixed coverage. In the common valid
case no membership search over the monomial lists is performed.

### Explicit transport option

Factor the substitution into two equalities. First leave the
table T arbitrary on both sides and replace the sole ordinary
price application by its descriptor evaluation. Extensional
equality of the descriptor lookup suffices for this step,
including out-of-domain coverages through the literal fallback.
Second substitute bandTables I sel for T and use perT_eq.
A caller with explicit tables may use the first step and
rewrite a checked table equality once, sharing it across slots.
The second interface computes the tables on demand. Both have
the same logical inputs at the final equality and neither makes
a running-time claim for this intermediate implementation.

### Sites below ten

On the first test band, supplied tables at slot 2 still took
1.48 s. Isolating just the eight maxima took 1.07 s. At each
ordinary site s < 10 all incoming lags 10 through 19 are beyond
s and the guard row is absent. This gives eleven zero rows.
The early term vanishes. The joint selection is 32 zeroes and
each of the six delayed selections is eight zeroes. By induction
a dot product with a zero list of any length is zero, even with
unequal list lengths. Thus the folded maximum starting at zero
is zero for arbitrary tables. Substitute zero transport before
computing the ceiling, retaining the full basic and direct
contributions. This removes up to three full table scans per
flag in an ordinary early window. Prove the zero identity once
symbolically so no literal transport table is needed in the proof.

### Checked digit reduction at the original width

In all 272 ordinary calls of the first test band, the largest
digit in each of the first three columns has at least one spare
bit. The last column has a single digit, with no spare bit.
For one digit use the remainder directly. Otherwise choose
a power of two N covering the count n, with N = 8 or 64.
When n > 64 or w = 0 retain the exact fold. First truncate z
to n digits. Test that masking with the repeated w−1 low bits
in N lanes leaves the truncated word unchanged. On failure use
the exact fold. This test is precisely guardIff in
Uniform2754IncompleteSideDigitVec.lean, so on success all N
digits are below 2^(w−1). The last N−n digits vanish. Expand
the word as a vector by vecDigit and apply reduce_le with d = 1,
k = log₂ N and comparison width w−1. The result is at most b
iff all n original digits are at most b. This is the same
predicate as for the exact fold by induction on n, including
n = 0. Equality follows by antisymmetry. This replaces 93 digit
visits on the representative load by 15 packed reductions and
three guards, with no change to the literal coefficients.

### Shared circuit experiment

The six slot tests on the intermediate perF at slots 2,15,17
passed. With explicit transport the early shortcut took the
first test from 1.48 s to 339 ms. The other two were 270 and
254 ms. Without explicit transport the three took 138,466,464 ms.
A trial of guarded digit reduction gave 370,269,262 ms for
the explicit version. Leave the simpler exact fold in place.

To measure reuse without specializing on j, abstract a band by
j, an offset lookup and a curried price function of t and ten
inputs. Offset zero indicates a zero basic site. Compute all
44 output words by the same acyclic graph for every descriptor.
At t below 36 choose the early, skipped or ordinary expression
by comparing t with j. Take the early count from the two
offsets. All sites with a positive offset add the replicated
bias supplied by the descriptor. At t at least 36 the terminal
formula is unchanged for j ≤ 27. Every donor dependency still
has strictly smaller slot number, even in a branch that will
not be used. Price and offset functions may be projections of
a single record. Test all three j values in one file, with one
body per slot and site, and compare the whole 44-word result
against the same independent reference as the fixed experiments.
This isolates the cost of sharing the graph from the price of
normalization and leaves the 194 finish outputs for a second
measurement. A subsecond check is the target at j = 15.

The shared 44-slot circuit generated by InteriorSlotShared2752.py
checked at 951,617,286 ms for j = 1,15,27 respectively. Peak RSS
was 750288 KiB. Scaling 617 ms for 160 ordinary flags gives
1.70 h for 1,589,312 flags. Charging every band 951 ms gives
2.56 h. These are timing projections for a probe and exclude
the finish outputs, value and proofs of arithmetic side bounds.
The price functions are still specialized to nine coverages.

For the shared finish circuit read the four arrival flags at
each of 44 sites in its own block. Each front reads at most
nine sites starting at j+1 in the block of j. The block and
position select an already defined site, since the last slot
in that block requests sites through offset 12. Split at
offset 11 and suppress offsets from j+3 for a triple. Take the
maximum of each part, with zero for an empty range. For guards
use block 11 and the same donor words and long-lag maxima,
with the separate guard bias at site 44. These formulas append
194 16-bit values to the same 44 outputs.

With --finish the same three checks took 919,571,252 ms,
769232 KiB peak, 8.81 s including startup and elaboration.
At j = 27 the guard bias includes direct allowance 17,
since 44−27 = 17. Omitting it failed just this case. The
corrected version passed all three. Proportional to ordinary
flags the middle case suggests 1.58 h, or 2.48 h assigning
the first timing to all bands. These are separate runs so
the smaller timings do not imply a negative finish cost.

### Scalar transport specialization

First eliminate the list fold for the six delayed terms.
Write the six additions in increasing k order starting at zero.
At sites 10 through 45 both clamped indices s−10 and s−11
are below 36. Choose each donor entry by the same enabled test
as the short and delayed rows. For a block index i form
d = b−i with natural subtraction. Disabled means exactly
1 ≤ d ≤ 3 and bit d−1 of f is zero. The bit is
(f div 2^(d−1)) mod 2. Thus only primitive comparisons,
division and a remainder are needed, without nested decidable
conjunctions. The six delayed values are zero when s < 14+k.
Otherwise their indices are automatically at most 31. Retain
the general fallback after site 45. This substitution changes
no tables and has no assumption on the supplied donor lengths.
It should remove one range traversal per flag per site and
simplify 10 enable tests. Compare on the same six tests.

### The ten ordinary inputs

The scalar test passed. With supplied tables the checks at
t = 15 and 17 fell to 196 and 205 ms. The ordinary branch
has t ≤ 35 and j < t. Thus min(46,t+10)−t is exactly 10.
Name the site values a through k (omitting g). The first two
tariff inputs are a,b and the third is k. The seven remaining
ones are the maxima of adjacent pairs in reverse order,
ending at c,d. Apply the lower bound u to each of these ten
inputs. The charge maximum remains the maximum of all ten
original numbers, before applying the lower bound. Use
max(a,b) = (a−b)+b to represent every maximum with two
primitive operations. By expanding the literal ranges of
lengths seven and ten, the expression then agrees term by
term with perT. Only the ordinary branch changes. This
eliminates fifteen indexed reads of the site list per flag
and allows the ten site expressions to be shared by both
the maximum and price computations.

### Early flag repetitions

Only bits at positions b−i−1 with i < b and b−i ≤ 3 of the
flag f are observed. For b = 0,1,2 use respectively 0,
f mod 2 and f mod 4. For larger b use f directly. For b = 2,
i = 0 reads the quotient after division by two, modulo two,
and i = 1 reads the residue modulo two. These are invariant
under reduction modulo four. All zero, short and delayed terms
therefore agree at s < 46. At other s keep the original flag.
This permits reuse across the eight occurrences at the first
four slots, four repetitions in the next four, and two in the
next four. Compare timings at the same slots, adding 6 and 10.

Applying the class at each site still constructs eight unequal
arguments before reduction. Instead map the slot function
over the literal list 0 repeated eight times, 0,1 repeated
four times, or 0,1,2,3 twice. For b ≥ 3 keep the full range.
These lists are exactly map (flagClass b) on range 8. In each
branch observe that every site index used when b ≤ 2 is
strictly below 46, as t < 12 then gives t+10 < 22. Thus changing
the whole map is valid even for unrestricted j. For b ≥ 3
the class map is the identity without a bound on the site.

### Integer ceiling adaptor

The 44 separate slot checks for band zero, with nine grouped
tariffs and the explicit transport table, took 4.71 seconds
after a 732 ms warmup declaration, peak RSS 664464 KiB. All
passed. The measurement excludes table checks. The exact early
slots at t = 2,6,10 consumed 39.3,43.2,84 ms respectively.

For the packed transport adaptor prove first the following
scalar rounding identity for arbitrary positive u, B and y,
writing A = uB. For every natural m and x,

    ceil(u (x A + m y) / (y A)) = ceil((ceil(x A / y) + m) / B).

For a positive denominator d use ceil(n/d) ≤ z iff n ≤ dz.
Cancel u, rearrange terms and use the equivalence

    a + m y ≤ c y  iff  ceil(a/y) + m ≤ c.

Indeed the left condition forces m ≤ c, and after subtraction
becomes a ≤ (c−m)y. Conversely multiply the right condition
by y and use a ≤ ceil(a/y)y. For B = 2^20 turn the outer
ceiling into a shift by 20 after adding 1048575. Handle y = 0
by the original expression. The calculation does not require
bounds on the numerator or the incoming transport. All proof
steps use scalar comparisons, with no case enumeration of sites.

### Mask calculation and carries

Use radix R = 2^48. Encode an arbitrary function v on flags
by E(n,v) = Σ v(f) R^f over f < n, using unrestricted naturals
for the summands. This expression is additive, commutes with
multiplication by a scalar and allows pointwise subtraction
under pointwise dominance. These three facts follow by
induction on n and do not require bounds. For extraction
require v(f) < R for f < n. Take the low digit by reducing
modulo R. For the successor index divide by R first, dropping
the low digit, and use induction. Reading the selected field
before shifting by 20 avoids interference from adjacent lanes.

For a block index a, let M(b,a) encode the eight indicators
of active b f a. There are four literal masks indexed by
b−a = 1,2,3 and all other lags. The all-enabled mask serves
both zero and larger lags. For the short triple take
X = M(b,a), Y = M(b,a−1) and Z the bitwise intersection.
Because each mask is a sum of distinct powers of R, Z encodes
the pairwise intersections. Equivalently check the 16 pairs
of literal masks once, since the indicators are determined
by those four classes. Then X−Z and Y−Z encode exactly the
two one-sided cases by dominance. A short triple (p,q,r)
therefore contributes p(X−Z)+q(Y−Z)+rZ and is bounded in
each lane by p+q+r. For the early two terms and six delayed
terms use a single mask per scalar. Add the common offset
times the all-enabled mask. The sum of the scalar bounds,
including the offset, below R suffices for all eight field
reads. Otherwise revert to the exact scalar evaluator. This
test is independent of the flag, even for arbitrary tables.

### Unrolled output arithmetic

The guarded flag representation took 3.71 seconds for the
44 explicit-table checks after warmup. At t = 15, testing
all eight complete prices alone against literals took 74.4 ms,
testing the eight fee charges alone took 14.3 ms. The four
separate column maxima took 6.06, 8.44, 9.37 and 1.09 ms.

At exactly ten tariff inputs, and a shape of length eight,
write the two direct prices as a,b and the remaining eight
as v₀ through v₇. The first two column arguments are the
maxima over v₀ through v₃ and over v₄,v₅ respectively.
Take both folds from zero. The third and fourth are v₆,v₇.
Use primitive natural addition, truncated subtraction and
division in the same order for every ceiling. For a,b the
donor numerator multiplies by alpha, weight and unit cubed,
then divides by h. For each other donor multiply its shape
entry by vᵢ and scale, dividing by prices. The fee is the
ceiling of h times cost divided by weight times unit to
the fourth. Expanding the two maps and zip at the stated
lengths verifies these tuples without positivity assumptions.
Keep the old evaluator for any other lengths. This may save
ten list projections, three maps and a zip per call. Compare
the full band, including the added pattern matches.

### Combined check

The unrolled output version took 3.63 s on the first band for
the 44 separate checks. Test the conjunction as one declaration
using List.all on range 44. Its truth is equivalent to the
44 equalities with no bit packing or additional hypotheses.
Kernel sharing may save reductions for transport, coefficient
projections and the repeated constants in successive calls.
Test both explicit tables and the same bandTables expression
at every slot. Set a hard memory limit at the same threshold
as the earlier probes. If needed split at multiples of four
slots to preserve the within-block reuse.

The combined check passed at 3.80 s for supplied tables, 4.66 s
for computed tables, peak 1664464 KiB. Both closed tests used
only propext. For computed tables this avoids the separate
table equality and the table literal. Finish may still consume
bandTables I sel directly by finishT_eq.

### Unrolled digit windows

To avoid recursion in the common column scans, use a fixed
group of eight successive digit operations starting at an
arbitrary index j, with an arbitrary initial maximum m. Each
step is a primitive shift, remainder and maximum by truncated
subtraction. Expanding the defining recurrence eight times
identifies the new maximum with highest z w (j+8) when m is
highest z w j. Begin at j = 0 and process one or eight windows.
First truncate z modulo 2^(nw). When n ≤ N and N is 8 or 64,
the first n digits are unchanged and the following N−n digits
are zero. To see this, use division of a remainder by 2^(iw)
with i < n, then reduce modulo 2^w, which divides 2^((n−i)w).
When i ≥ n the truncated number is already below 2^(iw).
This includes w = 0. Maxima of zero and a natural leave the
natural unchanged. Handle n = 1 by direct remainder and n > 64
by the original fold. Compare with the guarded packed variant
which required a spare bit test and scalar fallback.

### Isolating the slow early slots in the shard

Repeat band zero using slotF, D21, G221 through G235, and
sel_4_1, tab_4_1, chg_4_1 from branch bramcohen/opus-h1-band4,
files Uniform2752InteriorBandShardCert0210.lean,
Uniform2752InteriorBandTariffGroup21.lean and
Uniform2752InteriorBandSel0210.lean. In the timing probe
replace unused tariff fallback arms by empty tariffs and
the unused guard table by FN. All 44 equations use the actual
nine grouped literals, selected by the same pattern match.

| Version | t = 2 through 7 | t = 8 | t = 9 | 44 slots after warmup |
|---|---:|---:|---:|---:|
| Initial grouped perFT | 1280–1390 ms | 984 ms | 627 ms | 18.2 s |
| Only skip transport below ten | 161–197 ms | 216 ms | 246 ms | 10.3 s |
| Flag words and digit windows | 33–52 ms | 64 ms | 66 ms | 3.75 s |

At u = 16 the first positive basic site is 7. Every window
from t = 2 through 7 includes sites 7, 8 and 9. At t = 8
only two remain and at t = 9 only one. These are precisely
the positive sites on which the initial implementation used
an expensive scan of all-zero input. The second test changes
only this branch, leaving all nine descriptors and the tables
unchanged. No change to slotF or its equality is required.
