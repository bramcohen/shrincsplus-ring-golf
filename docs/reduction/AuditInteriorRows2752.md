# Checking all source states and the per-call price

Conditional pass for InteriorEveryDate2752 at e4e496421 and
InteriorPerCaps2752 at fe0dcb8cb on bramcohen/astra-w17-census.
I checked the interface arguments independently of the numerical
maximality claim. For the counts and peak case see NonceEveryAudit2752
at 8feb0ab51. The full numerical scan, EntryFit and the physical
history comparison still need their own certificates.

## PhysicalDate at 6.2.2.5.1.3

Use HistoryProgram at 5efba78c4 and HistoryTrace at 28d1f6740.
Fix the local arrays once before choosing the source. The use of
unscaled nonnegative elementary weights is essential. For a fixed
operation, source and output triple (count, side, admission) there
is at most one emitted destination. At the last block this requires
testing the incoming bit and forcing the outgoing bit false. Without
that test the two admission terms could map to the same destination.
At earlier blocks the outgoing bit stores the admission. At every
block the low bit of the outgoing flag recovers the side, since
reduction modulo eight preserves parity. At the last block discard
non-good ends before using addr. Otherwise the fallback address
could change the count and the flag.

For every retained term side_ratio gives the multiplier
scale (b+1) h / scale b c. Summing first over the actual output
counts in the required bucket gives a subsum of the raw array
row at c. All omitted terms are nonnegative. Only at this point
sum over incoming counts with the same compressed index. The
actual c belongs to that sum by c < 29. This supplies both
inequalities of poolStep and its positivity premise at every
other incoming count. The link uses the emitted code, which is
zero for a consumed local operation even when its stored mode
is nonzero. The ordinary operation carries its pending code
only in the old case. The plain case at code zero gives exactly
the next state's first component.

A pending code names its target block. At each flag the future
codes have strictly later targets than the local ones. Local
offset and free or forced status determine the code uniquely.
The key update preserves distinctness when accumulating over
flags, and zero is reserved for plain. Thus the first component
of the change key already determines the operation and next
flags at this source. Equal advanced vectors alone would not
suffice. For a missing source use the identically zero row.
For an ordinary source use poolStep and cancel the positive
incoming scale. At the first block use scaled_first with
r = 257/256 and rate d = r times the installed H entry. The
cap is equality for every d, even outside the alternatives.
Each ChangeSource selects the same step by the uniqueness
just proved. The mixture inequality before scaling is equality
by definition of w. This proves the two universal interfaces
for this choice of w only.

## Layout.priced_sel at 6.2.2.5.4.1.5.7.1

In InteriorBandRates.per at j < t ≤ 35 the exclusive endpoint
is t+10 ≤ 45. Thus v has length ten and the second recorded
field contains its maximum. The two leading prices and eight
marker prices all lie between 32 and 65536 under the recorded
bound. Use zero defaults after the eighth marker. For a valid
key at depth i compare its site offset 2+i to the actual
maxima in per. At an endpoint r = 7−i, hence 9−r = 2+i.
At a nonendpoint validity forces i ≥ 1, so the minimum with
7 in Gross.kind has no effect and 10−r = 2+i. The r=0
exception uses only v[9] and is necessarily an endpoint.
The direct and outer comparisons have the same denominator
32 times 2048. Suppression only decreases the supplied P.

Use distinct tags before projecting to points. They ensure
the two singleton uniqueness premises of priced_sel and injective
marker keys. Keep the very same coverage in polynomial, tariff,
Words.complete and the unique matching coefficient calculation.
Map the marker donor to coordinate 2+r. The zip maximum dominates
every input because all vectors have length ten, including the
two leading coordinates. Division by the positive common donor
scale gives the three inequalities uniformly in the chosen flag.
No step requires restricting J to the marker family. The local
bound is per call. A total over flags or a bound on an arrival
flag alone would not give this argument.
