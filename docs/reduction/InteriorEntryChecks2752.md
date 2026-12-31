# Entry checks for the selected bands

Use blockSrc from InteriorBandInputs2752 at 415c12ba0, with
[the final marker](InteriorTailMark2752.md). This supplies the arithmetic
steps of LowBillCensus §6.2.2.3.2 and §6.2.2.7.10.1. It uses the
nonnegative raw word and slot comparison as a separate hypothesis.

## No carry

Write D = 4096 · 360360 · 32^14, L = 2^320. These are the denominator
of Core.weights and law scale of Core.masks. Assume at most four sites
with maximum P ≤ 65536. Fix any entering count, outgoing count and
force, and let r be the indicator of force. Consider a law with a
distinguished day or none, and a further a ordered arrivals from the
support. For each target and each chosen day string, every entering or
new word has 16N possibilities including its four turns. A fixed target
has N choices counted with multiplicities across the target sum.
Consequently all mask coefficients combined at one outgoing count are
bounded by N(16N)^(c+a+r') · 4^a where r' counts the distinguished day
of the law. This counts every possible outcome before filtering. It
also bounds every partial profile total for a subset test, so the
stride in Core.masks suffices even at c=k−1, a=count−1. Dropping higher
powers modulo width cannot affect lower coefficients. Unions of the
resolved bits partition the outcomes, and subset inversion at each bit
subtracts a subfamily from its superset. Each digit subtraction is
borrow-free. After division and sixteen ceilings the total is at most

    L / (1024^a a!) + 16.

Here a missing law entry gives zero. For the weighted sum in Core.cell
fix m in 0..4, the number of extra arrivals *before* singling one out.

* Forced, a=m. The single multiplier is at most D · (P/32)^m.
* Plain, m=0. The multiplier is D and a=0.
* Plain, m>0. Each of at most four entries has a=m−1 and r'=1.
  The sum of their multipliers is at most
  D · 4(P/32)^m / (4096m), by dropping the incoming exclusions.
  This includes the first factor from the selected site. In particular
  the omitted 4096 in the code for scale is supplied by D.

Thus in every case the main term is at most DL · 2^m/m! and
the rounding remainder at most 16D · 2048^m. All terms are
nonnegative, so filtering by exits and splitting between tags is safe.
The sum of the five main coefficients is 7. The remainder summed over
five terms is below DL. Hence the test value t.2.2 is below
8DL < 2^431 since D < 2^101. This controls both packed sums
simultaneously. Repeated addition and scalar multiplication agree
with summing the fields, as every field sum is bounded by t.2.2.
This proves the carry check even for zero support or a missing tag.

## Divisions and compressed counts

Set K = centers b and H = centers (b+1), so K is 29, 7 or 4 and
H is 7 or 4. For all tail terms c ≤ 28 and m+r ≤ 14. The divisor is

    2^(4(c+m+r) + 4(c−K)₊ + 17m) · m!.

This divides CK.mass = 2^416 · 14! by the following
block split. At b=0 each arrival site is zero since 64 · 2^3 ≤ 1024.
The forced variant is absent, m=0, c<K and there are no tail cells.
At b=1 use c≤18 and K=7 to get 128+44+238=410. At b≥2 use c≤12
and K=4 to get 104+32+238=374. This proves Core.tailExact on every
installed block independent of exit thresholds. Extending b=0 to
arbitrary nonempty supports would invalidate this argument.

For a supported transition with actual counts c,h, divide the physical
component by S=16^(c−K)₊ at the source. Boundary.index at the source
is i=min(c,K), and sideCost multiplies this quotient by
T=16^(h−H)₊ at the destination j=min(h,H). Therefore the multiplier
needed for the grouped cost is exactly T/S. The original ordinary
weight is recovered by multiplying by S. At the first date use the
same quotient on each component after separating its first rate.
Dividing that rate by the handoff factor commutes with this operation.

* In the core c<K so i=c and S=1. Matrix.coreParts supplies
  T · 3963617280. The latter constant equals CK.mass/(DL) exactly.
  The four mask fees are in units of 2^88 each, hence division by
  CK.mass · (2^88)^4 gives precisely the stated normalized scale.
  The quiet mask is required M. A freed bit belongs strictly after
  the first date, so clearing it fixes the quiet mask. Its term is
  contained in the total. The subtraction in splitWith loses nothing,
  and sideBit uses the original mask for the quiet test. At the last
  two blocks everything goes left.
* Core.tailCell supplies 1/S through its exact divisor and T in its
  numerator, with keys (i,j) and the original exit test. The site
  base P−32i (truncated at zero) is at least P−32c. All coefficients
  are nonnegative, and the slot cap dominates each product. The tail
  ignores side until distributing physical contributions.

For each fixed block, flag and local mode use the common unrestricted
component sum, before deleting destinations by trace support, and sum
the normalized pairs over all c with the same i. Include each c only
once, without multiplying by the number of source states with that
address. This works whenever each source uses a subfamily of that
common row, as in the raw step construction. In particular, never
allocate a full copy of the tail separately to each side. The core
can contribute from only one c, and the total of the two tail
coordinates is bounded by the sum of the corresponding tail allowances
over c, exactly the sum gathered by Matrix.matrix. Thus the positive
parts of the two overflows above the core allowances sum to at most
the single gathered tail. Apply Response.fits_of_overflow. Every
actual outgoing h is at most post b, and h≤c+m+r, so its core index
is visited when m<active. For empty support positive m has zero weight.
For the tail use the same post bound and m+r≤14. All indices j≤H
are covered by gather, and b=0 has no physical c=29. Other indices
and missing entries have zero physical contribution. The source
uses list position 10−b, recovering b exactly in EntryFit.

These arguments compare entries given the local mass bounds, the
active path limits and the common row property. Proving those physical
hypotheses remains a separate obligation.

## Inputs of the three string laws

For §6.2.2.5.2.4 use the support subtype of Fin 4, with
p(d) = xs[d]/32 in ℚ and P' = P/32. The cap p(d) ≤ P' follows
from the maximum fold by induction on xs, including sites with
zero available count after exclusions. The order function sorts
by (day, original index), hence is a permutation even for ties.
Use the orbit argument in [InteriorStringFibre](InteriorStringFibre2752.md)
before invoking these constructors.

For fixed endpoints and dates let w be the sum of the joint rank
and turn weights times the applicable slot charges over compatible
choices. These are natural counts divided by positive powers and
rank alphabet sizes, multiplied by nonnegative prices. Indicators
can only replace a term by zero. Thus w is nonnegative for every
tuple, including an empty fibre. Keep the compulsory token in this
joint sum and take factor=1. Any external first rate or extracted
half can also be multiplied in since they are nonnegative. This
discharges cap, pos and nn for mandatoryLaw for all m. With no
compulsory token and m>0 take the predecessor of m as the implicit
parameter of ordinaryLaw, with the same cap and nn. The deductions
net p c i = max(p−c−i,0) never require c+i≤p. At m=0 without a
compulsory token use emptyLaw on the unique empty tuple, so no
distinguished index is required. In particular this works with
an empty support subtype. Every divisor is 4096^m m! > 0. All
finite alternative sums preserve nonnegativity.

## Arrival cap replay

Run with assertions enabled from the repository root.

    python3 -I -B docs/reduction/scripts/InteriorEntryChecks2752.py

The [driver](scripts/InteriorEntryChecks2752.py) checks the plan hash
and enumerates each selected date and each cap below q followed by q.
The reference rates function also asserts the site bound on every
nonzero site used by per, including sites not used for arrivals.
The run covered 9704 bands. The maximum arrival was 3681. Across
both terminal reads 151 distinct guards occurred with extrema 18
and 174. The single output line including LF has SHA256
d77ff701ed50a8d6d7a228acaa8b6c5ac478a2e347d41c638de1d682b2f80500.
This is a Python replay of the reference inputs. The Lean application
still needs their agreement with Rates.rates or a direct cap check.
