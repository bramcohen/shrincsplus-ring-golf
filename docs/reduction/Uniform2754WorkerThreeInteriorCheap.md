# Smaller per-band certificates for the interior sum

**For the affine bound use `--profile affine`.** Its inputs give
2,220,773,147 band ticks plus 3,752,528 spill ticks, so the target
for the new Lean total is **2,224,525,675 ticks**. The command-line
default reproduces the earlier binary calculation.

**Conditional paper bounds and integer replay.** For the
[selected grid](Uniform2752InteriorFrozen.md#selected-schedule-with-208-sieve-evaluations)
at `542a0b5a8`, the [generator](scripts/Uniform2754WorkerThreeInteriorCheap.py)
reproduces all 9,704 cases and compares each new numerator Y to
the corresponding original X. Every comparison passes, including
the nine zero ceilings. Keep one profile throughout a run.

| Profile | Guard | Slot charge | Upper Y/X for X > 0 | Band ticks | Including spill | J in µG, up |
|---|---|---|---:|---:|---:|---:|
| `binary` (default) | Strict growth | 15 bits, one exclusion | 0.975639 | 2,274,950,229 | 2,278,702,757 | 2,173.140295 |
| `affine` | Strict growth | 20 bits, up to seven | 0.941740 | 2,220,773,147 | 2,224,525,675 | 2,121.473003 |
| `private` | Private bits | Same as affine | 0.941181 | 2,216,172,174 | 2,219,924,702 | 2,117.085173 |

The default is the Packed row of [BandRebalance](BandRebalance2752.md).
That note's Strict OR row uses an earlier scalar trial. Here all
three evaluations use packed integers. The 3,752,528 spill ticks
are charged once across the 75 width/load pairs. Use 2²⁰ ticks
per µG. Use the exact tick fraction when applying the binary balance
with F rounded down at full precision. See [BandPacked](BandPacked2752.md)
for the distinction between that fraction and the displayed ceiling.

**Using the smaller J requires new tick proofs.** The original
per-band comparisons alone give 2,526,828,315 band ticks plus
spill, or **J ≤ 2,413.35 µG** under the physical and program
hypotheses of [BandSchedule](BandSchedule2752.md) and
[BandBalance](BandBalance2752.md). The table gives sums when each
Y replaces X and the ticks are recomputed. No Lean certificate or
kernel timing for these new rows is claimed here.

## 1. Statement

Use [BandSchedule](BandSchedule2752.md) with the guard choice in §2.
For each k in Fin 3 and q = 4,…,28 put u = 16·2ᵏ, D = u^q · 2^200.
For C = (branch, e, j) in `cases selected k q` use **that group's**
p = `previous k q C`. A path key orders these data differently,
as (branch, j, adjusted exits). Let X = `xOf (bandsAt k q) C`.

For a fixed profile define f k q C p as the natural-number evaluation in §§3–5 with ordinary
integer advances, and Y as its packed upper evaluation in §6. Use
zero off the selected domain. Only the value at the specified
predecessor is required. The two claims are

    Sound       avg a (avg r (sched k q C a r)) ≤ f k q C p / D
    Certified   f k q C p ≤ Y ≤ X.

Here `sched k q` is `(P k q).sched selected`. The first inequality
uses the physical hypotheses of [Interior §§1–5](Uniform2754WorkerThreeInterior.md)
and [Fold](Uniform2754WorkerThreeInteriorFold.md) on labelled draws.
The second is a positive arithmetic comparison followed by the finite
check in §8. With pos and dom for this very same P, apply
[Bands.joint_of_kernel](../../src/Uniform2752InteriorBandAssembly.lean).
The 1.037 relaxation of joint_of_route is unnecessary. In particular
the extra allowance on the sum supplies no part of Certified.

## 2. A smaller terminal vector

Hold the center labels at date 44 fixed. Among sets of noncenter
labels which, together with all these centers, witness the guard,
take one of least cardinality, breaking ties by label order. Keep
all h! orders with coefficient 1/h!, including the empty ordering.
This choice is in the positive description on the draw, before any
averaging. It leaves the path key unchanged. Each selected label
supplies a bit missing from the centers and **all** the other
selected labels. Otherwise one could remove it. In particular
h ≤ 4 and every ordering increases the union strictly at each step.
The sum of its ordering weights is one. Keeping every redundant
witness description in the mass would not justify this reduction.

Use the four-bit mask, the six offsets and the two histograms I_b
and O_b for a target column b from
[Sites §5](Uniform2754WorkerThreeEarlySites.md#5-final-column-and-ordinary-words).
Start with unit mass on zero and take c ordinary union steps with I_b.
For the next h steps with O_b use

    strict(v,O)[z] = Σ_(i OR j = z, i ≠ z) v[i] O[j].

Take coordinate 15 and sum over b, with its multiplicity, to obtain
N(c,h). By induction this counts the ordered columns and offsets
whose successive unions grow after the centers. They include every
ordering just chosen. Relaxing to these tuples may include additional
ones. The counts already sum over offsets. As in Sites §5 the position
bound is uniform in the target column for a fixed offset list, and
the tested columns are disjoint from the date-45 prescriptions.
Thus for the original guard rate g the terminal price is at most

    Z_g(c) = Σ_(h=0)^4 N(c,h) g^h / (1020^(1+c+h) h! 2048^h).

No conditioning on a successful choice of witnesses occurs. Nor
does this expression require a cap at one. Store ⌈2^200 Z_g(c)⌉ for
c < 4. At 4 store the maximum of ⌈2^200 Z_g(c) / 16^(c−4)⌉ for
4 ≤ c ≤ 12. The second component is zero at the terminal. Use
g from the original flags 0 and 4, respectively.

The optional private profile retains a set of still-private bits
for each earlier witness. At a new mask remove its bits from all
these sets and append its bits outside the current union. Discard
any list with an empty set. Lost bits can never become private
again, so this counts exactly the ordered tuples passing the
deletion test. The strict profile only checks the new set. Both
contain all orderings selected on the draw.

## 3. Prices, exits and the first date

Use blocks b = 0,…,10 with turns 4b through 4b+3. Let c be the
entering center count, m the number of extra arrivals, δ the
indicator of a compulsory arrival, and h the surviving count.
Use c ≤ q initially, c ≤ 18 at date four and c ≤ 12 from date
eight. Impose the corresponding bounds on h. The retained event
requires m+δ ≤ 14. Each label has at most one run in the block by
[BandSchedule §1](BandSchedule2752.md), so **c+m+δ ≤ q**. Keep the
actual exit count d = c+m+δ−h until testing the band.

For b < 9 set hi = e + 2·[b = 0 and u = 16]. For p > 0 set lo
by the same formula with p replacing e. In blocks 9 and 10
take hi = 33 and, for p > 0, lo = 33. At p = 0 take lo = 0
throughout. Drop d > hi and mark precisely when lo = 0 or d > lo.
Hence a retained path in this case has a mark, even for zero
exits in the first band. This implements the band directly.

Write φ for the incoming three-bit flag of
[Interior §5](Uniform2754WorkerThreeInterior.md#5-prices-using-three-earlier-masks).
Start at zero. Require the unresolved bit of j in its block.
In the first nine blocks set y = 1 for any unresolved turn
other than j, **including a freed turn**, and zero otherwise.
In the last two take y = 0. Continue at (2φ+y) mod 8.
The incoming flag sets have sizes 1, 2, 4 and then 8 through
block 9. In block 10 use 0,2,4,6 and at the terminal use 0,4.

Use the same [price pass](scripts/Uniform2754WorkerThreeInteriorPrices.py)
as Fold, with its [tariff](scripts/Uniform2754WorkerThreeInteriorFold.py)
and the band **high** limit throughout. The site integers sᵢ for
extra arrivals are in units of 1/U, U = 32. Write P = max sᵢ.
Each sᵢ is zero on unsupported dates and the replay checks
qU ≤ sᵢ < 4096 on supported dates. The immediately preceding
block cannot contribute to an arrival, so φ and φ xor 1
give the same sᵢ. Keep the full label deductions at extra
arrivals and at first sites.

For an ordinary slot write C₀ = 2^88. Let F and P* be its integer
fee and maximum in units of 1/C₀ and 1/U respectively. Take count
to be c before j and the grouped survivor index after j.

For binary use H = 2^15, n = min(count,1) and

    A = ⌈H F / C₀⌉,   B′ = A − ⌈H · slot.excluding(1) / C₀⌉,
    E = A − n B′.

This takes the ceiling for either zero or one excluded label.
The original charge is nonincreasing in the number excluded.
For affine and the private profile use H = 2^20 and

    A = ⌈H F / C₀⌉,   B′ = ⌊H F U / (C₀ P*)⌋,
    n = min(7, ⌊P*/U⌋, count),   E = A − n B′.

At P* = 0 the fee is zero and we set E = 0 without division.
In both rules n is no greater than the permitted exclusion c or
h of Interior §§4–5. Then 0 ≤ E ≤ A ≤ H. For affine with P* > 0,

    E/H ≥ (F/C₀) · (P*−nU)/P*.

This also dominates the original ceiling at C₀ for this deduction,
since H divides C₀. The replay checks every original fee ≤ C₀.
Preserve the full outgoing donor vectors. Only the final slot
charge changes. A resolved, free or first turn has unit weight.

In the block containing j use the original integer rate

    r = max(0, early−c, late−(c−hi)₊).

Keep the triple formula. Otherwise use the 208 evaluations of
[the selected grid](Uniform2752InteriorFrozen.md#selected-schedule-with-208-sieve-evaluations).
Select the legal small-site length at the interval's upper endpoint
R before choosing outgoing heads. The product of (r−l)₊ for that
fixed length is dominated by its value at R. The level ratios do
not depend on r. The coordinatewise maxima of sampled entries
include R and precede the positive linear map `mix`. There is
no monotonicity assumption on an optimizer's choice of length.

For a near endpoint of age z, the first one in place l among
the z+1 oriented bits has probability 2⁻ˡ. The compulsory and
immediate-exit cases each have weight 2^(−z−2). These are the
unconditioned averages of Interior §3. Apply the weights once.
Let M = 2^224 · 128 be the common denominator. Use indices

| Change | Meaning |
|---|---|
| 0 | ordinary, including absence and immediate exit |
| l | free turn j+l |
| 6+l | compulsory arrival at j+l with site and bit already paid |

Here 1 ≤ l ≤ 2 on triples and 1 ≤ l ≤ 6 otherwise. Omit a compulsory
mode on an unsupported date, where that arrival is impossible.
The first-site row for an input count group takes the maximum of
each of these integer coefficients over the true counts in the
group, as in `first_terms`. This is an upper bound even when the
maximizers differ.

## 4. Building a row

Use the [boundary scales](../../src/Uniform2752InteriorBandEnds.lean)

    K₀ = 29, K₁ = 7, K₂ = ⋯ = K₁₁ = 4,
    i_b(c) = min(c,K_b),   S_b(c) = 16^((c−K_b)₊).

A transition contributes its weight times S_(b+1)(h)/S_b(c) at
indices i_b(c), i_(b+1)(h), separately for each mark. The row
can sum over entering counts in a group since it must dominate
each one separately. Put K = K_b, L = K_(b+1), N = 2^80, Z = 4096.
There are 29,8,5,… input indices and 8,5,5,… output indices. Use
the books 0,1,2,3 on blocks 0,1,2–7,8–10 respectively.

### Small terms with their masks

Take c < K and m < 5. For each of the 16 unresolved masks let
A(r,m) be the integer field of [Fold §5](Uniform2754WorkerThreeInteriorFold.md#5-the-remaining-masks)
with day r compulsory, or r = −1 for none, at these c,h. It includes
the target average with common target word, the runs and
1/((2B)^m m!) at B = 2048. It rounds **after** inclusion-exclusion
in units of 2⁻³²⁰. A compulsory run carries no extra site or bit.

Let Q = lcm(1,…,14), R = 2B Q U^14. The following numerators
have denominator 2^320 R. Multiply each by S_(b+1)(h) and sort by
destination and mark. Products over empty ranges are one.

    δ = 1 on r     A(r,m) (R/U^m) ∏_(0≤i<m) (P−(c+i)U)
    δ = m = 0      A(−1,0) R
    δ = 0, m > 0   Σ_r A(r,m−1) (Q/m) U^(14−m)
                             · (sᵣ−cU) ∏_(1≤i<m) (P−(c+i)U)

Sum only over supported r. The last line singles out one dated
arrival by [Interior §6](Uniform2754WorkerThreeInterior.md#6-summing-blocks-without-fixing-names).
One can first replace every other site by the maximum, then move
the singled-out site to the first position since the slack in
the two-factor comparison is nonnegative. Averaging this bound
over the distinguished index permits summing all ordered dates
with 1/m!. The factor 1/m above converts 1/(m−1)! accordingly.

For nonempty support choose

    a = min(K−1+4+δ, min_(sᵣ>0) ⌊sᵣ/U⌋).

Keep only c+m+δ ≤ a. This loses no physical term by §3 and the
small-term limits. With no support take a = K−1 and m = δ = 0.
Clip both exit tests to a here, preserving the original number
of mark classes. Every exit tested is at most a. Translate the
factors by writing x = P−aU and yᵣ = sᵣ−aU on supported dates.
Use zero for x on empty support. All variables and constants
in the translated products are nonnegative. The ordinary basis is
1,x,x²,x³ and yᵣ times those same four powers. The compulsory
basis is 1 through x⁴. There are at most 20 or 5 terms respectively.

Sum equal monomials per field first. For a rational coefficient
w of total degree r store ⌈N Z^r w⌉. Evaluate on x/Z and yᵣ/Z
with a common denominator Z⁴, then take one ceiling per field.
This is `core_table` followed by `core_fast`. It bounds the
scaled mask field in units of 1/N. All rounding is outward.

### Tail terms

For c ≥ K or m ≥ 5 use the rank-free polynomial of
[Fold §4](Uniform2754WorkerThreeInteriorFold.md#4-a-polynomial-for-the-discarded-rank-tests).
Drop mask tests **before** rounding the word law. Its survivor
polynomial is independent of ranks and every slot fee is at
most one. Keep the two exit tests. Pool this mass for the larger
of the two flag continuations in each component, charging it once.
This is valid even when only one side is possible.

Use the coefficients of `Fold.tail`, with denominator 14! · 2^416
and both boundary scales already included. The variable at grouped
input i is (P−iU)₊. Set a′ = min(K,⌊P/U⌋) and x′ = P−a′U. At
i > a′ only degree zero survives. Else expand each power of
x′+(a′−i)U with nonnegative coefficients. Store coefficients with
the same N,Z rounding as above. If Tᵣ denotes a stored coefficient,
use the following three updates, starting from v = 0, in order
j = 10,5,0.

    v ← ⌈(v (x′)^5 + Σ_(i=0)^4 T_(j+i) (x′)^i Z^(5−i)) / Z^5⌉

This gives the tail entry in units of 1/N by Horner's rule.

### Applying the slot charges

Read the small-term mask bits in order 3,2,1,0. Write l and v
for corresponding fields with the bit clear and set. At a required
j take H v, and at a free slot take H(l+v). At any other bit use

    H l + A v − B′ (n v).

All terms remaining in the difference are nonnegative by §3.
For the packed operation form n v by adding (v AND maskₐ) shifted
left a bits, for a = 0 in binary and a = 0,1,2 in affine.
A mask selects entire fields with bit a of n set. This uses at most two multiplications by slot
scalars per bit. One can precompute the masks from row shape, bit
index, before/after choice and exclusion limit.

For b < 9 the unique quiet mask is the required bit alone if
present, otherwise zero. Each of its participating slots has
unit weight. Its field Q₀ in the initial 16 planes therefore
contributes exactly H⁴ Q₀ after these steps. Store Q₀ for y = 0
and ⌈(result−H⁴ Q₀)/H⁴⌉ for y = 1. In the last two blocks put the
ceiling of the entire result divided by H⁴ on y = 0. This partitions
the rounded mask fields. It never subtracts a separately rounded
upper bound on a different probability.

## 5. Sound and the ordinary integer program

### Pay the trace within one band

Use [sound_of_programs](../../src/Uniform2752InteriorBandProgramSound.lean).
Fix k,q,C. For each description x take

    price x = avg a (avg r ((P k q).mass x a r)).

This gives its cost premise by equality. The nontrivial obligation
is the **sum** of these prices times D over all members of C with
a given trace. All sums below are finite. The path description
and the band must be fixed before dropping negative information.
In particular, use the actual center runs, masks, first date,
branch, near case and guard choice of BandSchedule. Where the
small-site length is a choice, use §3's endpoint rule on the
recorded band and incoming data. It is legal by the first-site
hypotheses. [BandCover](BandCover2752.md) describes the simultaneous
labels and pointwise cover needed for this P.

Here is a finite program. Use a boundary number and true count,
flag and pending change as the state. Store the preceding block's
local data needed to distinguish parallel arcs in the destination
state, including m, the mask and the change chosen in the block
containing j. The day and kind of a local change are determined by its
index. Give **one** destination per such tuple, with no copies
for labels, arrival lists, ranks or ordinary monomials. Start
with one state per c, flag and change both zero, of weight

    I(c) = binom(q,c) (u−1)^(q−c)   for c ≤ q,  zero otherwise.

All inconsistent transitions and inactive rows have zero weight.
This can use a disjoint union of the finite sets for all dates
with a single initial copy per count. Give unused terminal
addresses zero flag, change and count and zero guard.

For each allowed transition use the following uncompressed
nonnegative factors.

* Take the exact probability of the indicated h and mask, summing
  supported arrival dates with the extra position charges, bits
  and reciprocal factorials of Interior §6, before rounding the
  word law. Use the actual mask rule and the slot upper charges
  of §3. Apply the high test and record the mark on this arc.
* Before the block containing j use ordinary transitions. In that
  block choose one change, possibly zero, and pay the corresponding
  first coefficient at the **true** c divided by M. Apply a local
  change in its designated block and consume it, otherwise carry
  the change and use a plain transition. After consumption the
  continuation is ordinary. There is no second change.
* The terminal weight is 2^200 Z_g(c) from §2. There is no pending
  change at the terminal.

Map each supported description to these vertices and arcs by
forgetting the data summed in the weights. Extend the map arbitrarily
off the band's members. For a trace τ, the required full-product
inequality is

    D · Σ_(x in members C, trace x = τ) price x
       ≤ I(c₀) · (∏_(b=0)^10 w_b(τ)) · 2^200 Z_g(c₁₁).

To see why this pays all members at once, expand the left side in
draws and descriptions. Discard unrealizable terms. On the others
keep the prescriptions and compatibility tests below, dropping the event restriction
and unused negative tests only after the positive choices have
been recorded. Enlarge the resulting sums by completing sums of
nonnegative terms. Use the following order.

1. Choose the initial labels. The initial owner probability and
   the sum over their names give I(c₀)/u^q. Fix the run lengths,
   dates, masks and local choices within the trace for the position
   estimate. A compulsory A is already a first marker. Count it once.
2. Sum compatible label assignments by the matching argument of
   Interior §§4–5. Move the indicated within-block post-j requests
   behind the arrivals, leaving the prescription order on each
   label unchanged by the crossing exclusion. At fixed matching,
   backward induction over feasible prefixes pays a head its full
   excess and the basic part of a nonhead at most (q−d)Lₛ/q
   when d named labels are excluded. This is at most Lₛ−d.
   The c+l extra-arrival exclusion, the two first-marker exclusions
   and the entering or surviving labels for a slot are available
   in that order. The latter can be weakened as in §3.
3. Eliminate donors in increasing root order using the selected-site
   inequalities, retaining the first and exit allowances. The
   incoming flag can omit only absent source roots. Extra bits
   from a free slot enlarge the price. Use the maximum of the
   outgoing vectors and the uniform target-suffix estimate as in
   Interior §5. This pays the **sum** of compatible matchings
   and monomials. It does not allocate a separate full product
   to each assignment.
4. Sum the remaining words. Use the common target rank within a
   block and independent helper words on distinct labels. A label
   used again in a later block has fresh words. The near cases
   with the same change sum to its one coefficient. The position
   bounds were uniform in the indicated target bits. For each
   list of guard offsets apply §2 and sum over ordered witnesses,
   with 1/h! once. The date factorials likewise occur once in the
   ordered lists of extra arrivals. Summing over exact times and
   run lengths consistent with the trace gives the transition
   probabilities above.

The independence and separation statements here are the physical
inputs of Interior and Sites. In particular these steps use the
unconditioned column and word laws with tests inside the sums.
They do not infer independence conditional on a successful
description. Completing each block sum after the uniform bounds
can admit incompatible concatenations, all nonnegative. This
proves the full-product inequality with both denominator factors
cancelled. It is vacuous for an empty fiber.

For each member the first nine exits give `PathKey.Matches` and
the adjusted key. Section 3 gives `Program.exitMarks`, including
p = 0. Hence [Program.trace_pay](../../src/Uniform2752InteriorBandTracePay.lean)
gives `BandProof.pay`. An unmarked trace has an empty selected
fiber. No credit moves between two bands.

### Check the physical program

Take [Inputs](../../src/Uniform2752InteriorBandProgram.lean) with
den = N, front = M, the two terminal vectors, the blocks in
order 10 down to 0 and the initial row I(0),…,I(28). Use one
`FlagIn` per incoming flag with a plain operator and the local
changes of §3. Only the block containing j has `first = true`.
Read an entry as two triples of nonnegative integers (clear, set,
tail), one for unmarked and one for marked. Omitted entries are
zero. Store the mixing coefficients of §3 in `fi.mix`.

For [EntryFit](../../src/Uniform2752InteriorBandEntryFit.lean)
fix block, flag, local mode, both grouped counts and the mark.
For each true entering count in the group take the plain or
locally modified transition weights above **without** the first
coefficient. Multiply each by S_(b+1)(h)/S_b(c) and sum over
this input group, all its transitions to that destination group
and the indicated mark. Keep responses y = 0,1 separate in a
pair (l,r). This defines `phys`, zero on missing indices. Let
(A₀,A₁,T) be the stored fees divided by N. Section 4 bounds
the two small-term sums separately and the tail **jointly**.
Thus

    l ≤ A₀ + T,   r ≤ A₁ + T,   l+r ≤ A₀ + A₁ + T.

These are precisely [Fits](../../src/Uniform2752InteriorBandResponse.lean).
For any nonnegative child values v₀,v₁, splitting at their
minimum now gives

    l v₀ + r v₁ ≤ A₀ v₀ + A₁ v₁ + T max(v₀,v₁).

For one true c, divide its unscaled local weights by S_b(c) to
get the weights of [PhysicalStep](../../src/Uniform2752InteriorBandPhysicalStep.lean).
The side sum includes S_(b+1)(h), so its two coordinates are
bounded by `phys` by inclusion in the preceding sum. There is
just one copy per local outcome for that source. This inclusion
is per source, even if different histories have the same address.
The address link uses the actual flag update and the pending
change after this arc. A carried change uses mode zero with a
changed continuation. A consumed change uses its own operator
with ordinary continuation.

For `MixFit` take the corresponding maximum over c for each
change rate. For the first row, restrict each local weight to
successors bearing that chosen change, including the zero
choice. Summing these weights against the true change rates
and restoring S_b(c) gives the program edge weight. Section 3
bounds each rate by the stored entry divided by M. This is
the `first` constructor of
[PhysicalDate](../../src/Uniform2752InteriorBandPhysicalDate.lean).
On an ordinary row restore S_b(c) directly. Unused rows satisfy
its inactive alternative.

For clarity, the lookup conditions are as follows. Each flag
appears once. At the outgoing boundary each live change has all
the indicated flags since date support is independent of φ.
The indices for changes in distinct blocks are disjoint, and the
free and compulsory ranges are disjoint from each other and zero.
Thus carrying later changes and adding current ones preserves
distinct indices. No change passes back through the first row.
Right children missing in the last two blocks only occur where
the set response is impossible and the same left child is used
for the pooled tail. Every first mix has the boundary width.
The initial row has the exact binomial weights, with no
positive entry above q. Terminal flags and counts meet the
bounds of §2. This supplies `Ends` and the initial and terminal
conditions of [physical_program](../../src/Uniform2752InteriorBandPhysicalProgram.lean),
hence `Program.Checked`.

### Evaluate with ordinary integers

For each response use the child with the specified y, taking
the componentwise maximum for the pool. Let O and M₁ denote the
resulting nonnegative weighted sums with the unmarked and marked
integer triples respectively. Write V for the total suffix value
and E for the suffix requiring a mark. At a transition form

    total = O(V) + M₁(V),       over = O(E) + M₁(V).

Indeed a mark on this arc discharges the requirement regardless
of future marks. The terminal has E = 0. For an ordinary or a
carried row round both results upward after dividing by N.
At the first row multiply the **undivided** results for each
change by the integer mixing entries, sum, then take one ceiling
per component after division by N M. At the root take the dot
product of I with E for flag zero.

This is [value](../../src/Uniform2752InteriorBandValue.lean)
with exactly the lookup order just described. It returns
`some f`. The rational version uses the same keys and lengths,
exact divisions and no ceilings. Induction backwards over the
blocks, including each pending change, shows that both rational
components are bounded by their integer versions. All scalar
weights are nonnegative, max is monotone and N,M are positive.
The initial sum preserves the bound. This proves the
[RecurTarget](../../src/Uniform2752InteriorBandTargets.lean)
obligation and the evaluation field of `BandProof`. Together
with the trace inequality this gives Sound.

## 6. Certified by an upper evaluation

### Independent fields in a natural number

Use radix B₀ = 2^192. With k′ input indices, n survivor indices
and t mark classes, write L′ = k′nt. Use t = 2 when 0 < lo < hi
before any clipping, with the unmarked class first. Otherwise
use t = 1. Index the fields by (i t + tag)n + j′, where i,j′
are the compressed counts and the single class has tag zero.
For the small terms put mask planes outside these L′ fields.

In each small-term template check that the sum of **all**
normalized integer coefficients across all planes and monomials,
plus 16L′, is below 2^85. For a tail template use the analogous
sum plus 3L′ below 2^81. Each variable divided by Z is in [0,1).
These bounds therefore cover the field sums throughout evaluation,
including one rounding allowance per small field and three per
tail field. Padding by Z⁴ or Z⁵ adds at most 48 or 60 bits.
The four mask steps add at most 80 bits. In a charged step even
the minuend uses at most the sum of the two inputs times H. Forming
n v uses at most three extra bits before multiplication by B′,
and the product is at most A v. Subtractions are fieldwise
nonnegative, including removal of the exact quiet contribution.

For division by 2^w add 2^w−1 in every field, shift right w bits
and clear the top w bits of **each** field. This removes the
low bits imported from the next field. The margins above also
cover the addition. Consequently all these packed operations
agree with the indicated independent integer calculations.

### Two continuation values in a product

Before each advance take the largest total component v among
its child vectors. Use s = max(0, bitLength(v)−87). Replace every
child component a by ⌈a/2^s⌉ in the product and multiply the
extracted answers by 2^s before applying §5's row rounding.
The over component is between zero and the total by induction.
The common shift therefore gives mantissas at most 2^87 for
both components and both sides, including their componentwise
maximum. In particular a ceiling can require 88 bits.

For each of the clear, set and tail matrices use its own child
vector. Equal vectors can share a product by adding the matrices.
For t = 2 insert a gap of n fields after each pair of rows.
Write z = B₀^n and V*, E* for a child's two mantissa vectors
packed in **reverse** survivor order. In the matrix put unmarked
and marked rows Oᵢ, Mᵢ in forward order. Multiply

    (Σ_i z^(3i) (Oᵢ + z Mᵢ)) (V* + z V* + z² E*).

Read fields (3i+2)n−1 and (3i+3)n−1, numbering from zero.
These are the middle coefficients of Oᵢ V* + Mᵢ V* and
Oᵢ E* + Mᵢ V*, the total and over in §5. Each length-n
convolution is supported on 0,…,2n−2. Terms starting n
positions earlier end just before the desired field. Terms
starting n later begin just after it. This also separates the
unwanted degree-three term from the next row's read positions.

For t = 1 use just the consecutive rows times V*, reading
(i+1)n−1. For lo = 0 every arc marks, so over equals total.
Otherwise these are the two final blocks at p > 0. No new mark
is possible there and the child over components are zero,
so over is zero. The sum of the three matrices' integer fields
is below 2^86 by the two template bounds, unit slot weights
or less and at most 2L′ extra ceilings. At a fixed product
coefficient each matrix digit meets at most one mantissa.
Thus even summing all products gives coefficients below 2^173.
There is no carry through a read position.

After restoring the shift, each product uses upper child values.
For the actual s at that call they dominate the unshifted ones.
Monotonicity of the **ordinary** program suffices by backward
induction, with the same argument for all pending changes and
the first-row mixture. There is no need to prove monotonicity
of a shift choice. This proves f ≤ Y.

### The finite comparison

Decode the two base-six plan words per width and load. In each
of 3,825 groups start p at zero, clip the selected menu to q,
append q and set p to e after each band. Match each X by the full
key (u,q,j,branch,e), including p = 0 cases. Check that the old
tick is the ceiling at X and that no rows remain. Verify Y ≤ X
by integer comparison on all 9,704 keys. The worst positive
ratio for affine is at group 1988, u = 64, q = 4, j = 27,
triple, e = 4, p = 0. In particular

    1,000,000 · 4935362373082652805254709
       < 941,740 · 5240687766410428870904910.

The nine original zeros have Y = 0. This gives the stated
per-case Certified comparison on the original rows. For the
repriced rows use f ≤ Y directly and supply the new ticks and
total to [joint_of_route](../../src/Uniform2752InteriorBandRoute.lean).
The arithmetic check in §8 is executable evidence. A Lean
proof must establish these comparisons in the kernel.

## 7. Lean cost test

First test a single band end to end. Group 1964 has a first-row
change and the tight binary comparison. Group 1988 tests the late
first date and tight affine comparison. Include group 1836 for a
zero. Then take all endpoints of group 32 (width 16, load 22,
triple, j = 10) and group 924 (width 16, load 28, other, j = 7).
The latter has six endpoints including the full load. Use
`--group` to obtain the exact expected values. Test the packed
comparison against Y before asking for the full tick sum.

1. Prove the generic arithmetic rules on natural numbers with
   explicit digit bounds. Keep a scalar row specification.
   Separately test a closed packed row with 5 inputs, 5 outputs
   and both tags. Use closed terms and kernel reduction, including
   the cost of checking the digit bounds. A test of evaluation
   outside the kernel cannot settle the cost.
2. Build normalized coefficients once per structural shape.
   Generate the mask fields and tail counts from the word
   profiles and exact combinatorics. Prove the small-term and
   tail inequalities separately. Use a list of packed nonzero
   monomials per shape. Cache the repeated digit masks and gap
   insertion masks. For block zero no arrivals are supported,
   so the large word has just the constant term.
3. Compute prices once per band, the guard counts once overall
   and the first sieve at the selected grid points. Share each
   core and tail evaluation between the two low-bit flags with
   common arrivals and across free variants. Local forced days
   need separate evaluations. Fold the slot bits after this
   sharing. Charge the donor and transport work explicitly.
4. Insert the gap in §6 by successively separating groups of
   rows at descending powers of two. At each step retain the
   lower half of each group by a mask and shift the other half
   by the number of inserted fields. This is `shifts` and
   `operand`. For five input and five survivor indices the
   two-tag product has at most 13,440 by 2,880 bits per response.
   One tag needs 4,800 by 960 bits. The corresponding raw
   sixteen-plane words have 153,600 and 76,800 bits.
5. Check addresses, initial and terminal values and the
   first-row mixture on the same closed inputs. Split final
   comparisons by load or band with exact finite coverage.
   Record CPU seconds and peak memory separately for setup,
   prices, matrix construction, recurrence and closing the
   inequalities. Include proof checking and repeated setup across
   modules in the projected cost.

The [companion](scripts/Uniform2754WorkerThreeInteriorCheapCheck.py)
counts the following operations on the selected plan. Inputs
count evaluations after sharing only the indicated flags and
free variants. Core and tail count possible coefficient products
before zero removal. Add up to three Horner accumulator products
per tail evaluation. Folds count complete mask reductions. Charged
counts their ordinary bit steps, excluding required and free
bits. Each advance takes at most three matrix products, fewer
when a matrix is zero or child vectors coincide.

| Inputs × survivors | Tags | Inputs | Core | Tail | Folds | Charged | Advances |
|---|---:|---:|---:|---:|---:|---:|---:|
| 5 × 5 | 1 | 227482 | 3793640 | 3361830 | 516948 | 1885992 | 650148 |
| 5 × 5 | 2 | 232824 | 3456930 | 3412390 | 625588 | 2221340 | 835212 |
| 8 × 5 | 1 | 4925 | 51600 | 72775 | 13300 | 45800 | 20500 |
| 8 × 5 | 2 | 7076 | 68077 | 104943 | 17744 | 61294 | 31232 |
| 29 × 8 | 1 | 3825 | 3825 | 0 | 4050 | 15500 | 5925 |
| 29 × 8 | 2 | 5879 | 5879 | 0 | 5985 | 23559 | 7339 |
| Total | | 482011 | 7379951 | 6951938 | 1183615 | 4253485 | 1550356 |

Use measured costs for the six shapes separately. For a budget
of five CPU hours the **entire** calculation must fit in 18,000
CPU seconds, about 1.855 seconds per band including amortized
setup. The operation counts give test sizes. They do not predict
how long Lean will take.

## 8. Replay and tick files

Use Python 3.11 or newer from the repository root with the
[plan](../../src/Uniform2752InteriorBandPlan.lean) and
[original tick inputs](scripts/Uniform2752InteriorBandTicks.sha256)
on main. This command runs all three profiles and verifies the
[output manifest](scripts/Uniform2754WorkerThreeInteriorCheap.sha256).
For the default alone use just `binary` in the outer loop and omit
the final whole-manifest check. The generator always checks the
four hashes of the requested profile before writing.

```sh
set -eu
driver=docs/reduction/scripts/Uniform2754WorkerThreeInteriorCheap.py
work=$(mktemp -d)
for profile in binary affine private; do
    for i in 0 1 2 3; do
        python3 -IB "$driver" --profile "$profile" --shard "$i" > "$work/run$i" &
    done
    wait
    python3 -IB "$driver" --profile "$profile" --work "$work" --combine "$work"/run?
done
manifest="$PWD/${driver%.py}.sha256"
(cd "$work" && shasum -a 256 -c "$manifest")
```

With no `--shard` or `--combine`, one process recomputes every
case. For example `python3 -IB "$driver" --work "$work"` produces
the four binary files. The name binary refers to the slot rule.
All output files are ASCII. For a quick test `--group 1964` on
the default prints `1964 4 639342949174660952401824`. With
`--profile affine --group 1988` the line is
`1988 4 4935362373082652805254709`.

The temporary shards are split by load for reuse of price tables.
Each line contains the zero-based group i, endpoint e and Y.
The combiner checks keys and ceilings and relies on the saved
arithmetic. The digest covers these triples with single spaces and
a final LF per line in plan order, endpoints increasing.

| Profile | SHA-256 of ordered triples |
|---|---|
| binary | `b844949eacf0f098625849cba4557b66e0209f45b7382900b25507d3650f0d52` |
| affine | `6d6bd54d6aa88b08c88abf1a5d0f18d1825fce12337949aa73c11dedd5a5dbed` |
| private | `261be731b3a23ba6f5f69f14e5171bd3bffc04bfe3dd44717218d0f0f0f385e9` |

The four files `$work/$profile/part0` through `part3` use the
[band generator's format](scripts/Uniform2752InteriorBandTicks.py).
File number i mod 4 receives the line

    i e Y ceil(weight(u,q) · Y / (u^q · 2^200))

in that order. The plan, cases and predecessor rule are unchanged.
These files supply new numerator and tick inputs. The original
generator hard-codes its old band sum in `collect` and its old
total in `final_module`. A new Lean table generation must use the
corresponding **two** sums above and prove the resulting per-case
and total inequalities. No generated rows are needed in this note.

After replacing the original Lean rows, use `--no-reference` on
each command to regenerate from the fixed plan without reading
those rows. This still checks the output manifest and the new
tick sum on a complete run. It skips the comparison to the
original X and says so in the output.

### Independent checks

From the repository root run

```sh
check=docs/reduction/scripts/Uniform2754WorkerThreeInteriorCheapCheck.py
python3 -IB "$check"
for i in 0 1 2 3; do
    python3 -IB "$check" --audit "$i" --profile binary
done
```

The first command reconstructs the strict guard counts by subset
inversion and the private counts by the
[four-vertex polynomial](BandGuardClosed2752.md). It checks 65
coefficients of each kind and prints
`Guard coefficients 65 strict and 65 private`. It enumerates a
superset of possible
translations from the support and the lower bound qU. For each of
792 core and 1,664 tail shapes it compares a test point with the
untranslated formulas. For the core it also sums the 16 masks
independently for both slot rules and four placements of the
required and free bits. Its last line is

    Core fields 1535152 tail fields 155322

These tests sample the arguments of the polynomials. Section 4
gives the comparison for all arguments. The four audits run
every case for the chosen profile. They unpack the operators
into scalar rows, compare the packed products on rounded children
with the ordinary advances, recompute f on unshifted children,
then check f ≤ Y ≤ X. They cover 2,633, 2,372, 2,347 and 2,352
cases respectively. Change `--profile` for the other two sets
of operator checks.

Python 3.11.16 and 3.15.3 produced byte-identical ordered rows
and matching hashes for all 12 parts. In a four-shard 3.11.16
replay the default took 305.22 CPU seconds summed over the four
workers. The largest per-process peak was 536,887,296 bytes.
These are Python measurements only.
