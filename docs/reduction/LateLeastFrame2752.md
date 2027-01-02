# Least representable prices on the existing late tape

Paper route for Wider Late on RT-14b, 23bac364036feb0ddd7edc2f722462835f25f7e6.
Keep the exact checkers, the sparse lookup layout, all 22 loads and
the original number of backward steps. Replace the stored payments.
The construction below is conditional on success of the old checks.
It does not presuppose a bound comparing a single page across loads.

## Statement for the transcriber

Fix the concrete witnesses used to establish Run.Shared.Load,
including n, u and the opening limit N. Assume the original bank
tests and optCoarse and optBill checks used to build Paid. Retain terminal levels, atom bank, shared Directory
and Map, pass boundaries, and the marker. Assume the concrete packing
conditions checked by scripts/LateLeastFrame2752.py. There exists a
new bank common to these loads, and for each load a new set of
Charges and Frames, obtained by the reconstruction below, such that

* Certified, Pooled and TermValid hold for the new bank,
* the same Span.scan, optCoarse, optBill, Tape.range and Tape.pooled
  requirements and Tape.start at N hold,
* all decoded rate and paid values on the consulted positions weakly
  decrease, and all optional lookups keep the same presence bits.

The comparison is between *decoded values*. Comparing two integers
containing multiple digits is insufficient. Keep the queries and
integer roundings of the source. This result is for the high direct
path. If a downstream user requires the old table by identity, port
its check to the new prices or retain that part of the bank.

## Bank

For each position and digit index collect the right input of every
Bank.check comparison against the read at that key. In particular:

* use column 0 at e=l=0 and i=false, then all columns 1..5 for
  e+l≤10 and both i. Include both output flags and separate t=0
  from the sum at t=1,2 as in compareRow.
* use Sums.test for 1..5, d≤28 and both Boolean arguments.
* use TermRows.test for all four terminal families and d<9, including
  both its fine demands for k<4 and the merged pooled demands. Use
  Atoms.digit and TermRows.last exactly as in LateDirectTermCases.

For each key take the maximum, default zero. Sum any contributions
inside a single demand **before** taking this maximum. The original
Bank.read dominates that maximum. Choose the least 21-bit digit whose
decode dominates it. The code exists since the old code is a witness,
and the decoded price cannot increase. In each row take the hull of
the nonzero positions, permitting zero interior digits. Empty rows
get header zero. Each hull lies inside the old span, so the total
size fits since the old spans were disjoint. Repack consecutively.
The maximum compared index is 28. The five-bit start and length fit
and both 18-bit offsets fit. Preserve zero outside the stored range.
The old tests therefore hold, including at aliases of a position.
The regenerated bank replaces the definitions behind Shared.rates
before the checks. For a comparison theorem abstract both tables
throughout the checkers, since Load fixes the bank by name.
Using slice_eq, any slice with nonnegative gains is monotone in the
pointwise reads even if its packed length or offset changes.

## Terminal and charge data

Keep each of the 264 terminal words' low nine base bits. At every
triangular entry choose the least 18-bit code whose Span.readPrice
dominates the left side of Span.rowTest. This is possible by the old
check. At fixed base the zero code pays zero and positive codes are
increasing, including at exponent boundaries. All Span.scan results
follow. For each base bill take the least 19-bit code paying at least
Ends.sum4 of optOther with the new rounded end and bank. For each
present detail choose the least **positive** 19-bit code paying at
least Ends.sum4 of optKept with the corresponding optEnds. Use the
same key lookup as optBill. The detail formula decodes code minus
one, so present zero costs one. Preserve all absent entries.

The two required amounts weakly decrease. In LateDirectReuseBills
the price alternatives use fixed state tests, while the peak is a
maximum. The lower and upper sums in LateDirectSumRun multiply by
nonnegative coefficients frozen by the grid and use monotone slices.
Thus the old codes witness feasibility. Keep the directory and
presence bits, so Charges.access finds the same optional positions
and Charges.book takes a minimum of no larger values. Pad unused
final word positions with zero. For out-of-range lookups emit zero
blocks beyond the array, never a new nonzero default.

## Frames and the carry condition

Proceed from b=10 down to 1, using shared width 16 from b=2 onwards
and the three separate width pages at b=1. Keep the group headers
and exactly the nonzero half and pool positions. At each present
position choose the least **positive** 19-bit digit paying the
required charge in Run.test or testPool with the new successors.
Use K.row at the stored offset, even if a position has no caller.
Here decode is on the digit itself. A missing slot remains missing.
At b=10 the raw guard is vacuous and charge ignores the continuation.

For the induction step the invariant is pointwise comparison for
both Tape.full and Tape.short with the original tape. The fallback
of full is the same marker. The fallback of short uses step at that
block with the next full page. In fill, lift does not depend on the
prices. The access branch and fallback branch therefore match.
The missing positions of short must still compute the fallback.
One cannot just give a missing position the price zero.

To verify monotonicity of step, the only problematic operation is
the extraction of lanes from combined. Run.pair is
min B (v false) + R * v true, with R=2^8192. Both components are
monotone. The low and middle loops form nonnegative linear
combinations with coefficients independent of the rates and page.
When safe holds, the sum of the low components is bounded by
budget + midBudget < R. Indeed each digit is below 2^bits, each
power product at most D^n A^n, each clipped component at most B,
with at most n+1 outer and n+1 inner terms. Thus remainder and
quotient recover those two sums exactly. Without this condition
the remainder claim is false already for R−1 and R. When safe fails,
raw returns the same C. The unpaired tail is monotone by slice_eq.
Both the threshold and safe are independent of the changed prices.

Consequently the strict raw guards persist, the old codes suffice
and the least feasible ones give the invariant. The same argument
for the ordinary product and sum in LateDirectRootRun preserves
the marker test and the opening bound. Width sharing uses the same
data at b≥2. No width-16 comparison of the b=1 pages is assumed.

## Implementation and cost

Generate native integer arrays as untrusted witnesses before the
checks, reifying only the final literal words. Use the existing
separate kernel checks at exactly their current splits. Avoid
unfolding the generator in those proofs. Materialize each missing
one-step fallback at most once per queried key in generation.
The proof above justifies the design. The installed correctness
theorems can still consume the checks alone. No generator output
is trusted and there is no change to the receipt, including rounding.

The scan of the old headers finds 37897 and 114278 active body
digits. The unoptimized number of scalar bank comparisons is
1740 + 97240 + 171100 + 16280 = 286360, including idle comparisons.
In addition the producer needs 52932 terminal targets, 26466 base
and 92022 present detail targets, 293966 present fine and 8352
present pool frame targets. These count target calculations, not
individual integer operations. The checker keeps its old number of
positions and splits. Native reconstruction adds one sweep plus
fallback work. Kernel and elaboration time, memory, literal emission
and all old checks on the regenerated arrays require a pilot.
A first test is n=28 through all three openings with old rates.
Test regenerated rates separately before combining them.

The script finds 132 distinct header and fine-presence pairs.
Store each 1044-bit header followed by the exact number of fine
bits given by its lengths. Use an eight-bit index per frame.
Add two pool bits per k, twelve size bits per charge table, its
two detail bits per position, and nine base bits per date.
The total is 480382 bits or 80064 characters at six bits per
character before declarations. No charge base value or terminal
mantissa is included in this layout. The script checks layouts
and counts only. It does not reconstruct the price arrays.

## The low caller

At loads 3 through 6 keep Uniform2752LateDirectLow. In spanInvPage
the two rate-dependent amounts use Ends.other and Ends.kept. Both
are nonnegative weighted sums of the same slices with the grid,
levels and cut fixed. The min of these prices is monotone. The
lookup step in LateDirectBankCheck uses detail and pool, sums,
positive scaling and upward rounding, with no ordered choice based
on prices. The array indices and validity tests of memoize are
independent of the input values. Induction on suffixPage and then
the two remaining steps of memoSchedule bounds every lowNum by
its prior value. Thus the old twelve directFee comparisons remain
available with regenerated rates. Recheck all twelve in the pilot.
