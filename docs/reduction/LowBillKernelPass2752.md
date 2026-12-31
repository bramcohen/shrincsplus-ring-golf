# Lean 4.33.1 pass on both section six rankings

Use [existing checks](LowBillKernel2752.md) for names and single
donor seconds and [projected checks](LowBillProjected2752.md) for
supplier estimates. This supplement changes no ranking inputs.
It applies the lead's performance report. A benchmark on the
actual toolchain remains necessary.

## Evaluation boundary

Keep the quantified correctness proof separate from each closed
numeric comparison. In the closed calculation use Nat literals,
successor, addition, truncated subtraction, multiplication,
division, remainder, gcd, powers, beq, ble, bitwise and/or/xor
and shifts. Use a closed Boolean equality with decide +kernel.
Do not use plain decide or rfl to request expensive kernel
evaluation. The historical ranking already selected decide +kernel
so assign no savings for merely keeping it.

Eliminate equality with a free index from hot arithmetic. Prove
individual closed cases and combine their theorems by case analysis.
For a bit scan use an explicit small structural fuel equal to a
known width, shifting the operand and checking zero remainder at
the end. A padded width also works. Never recurse on the value of
a large operand. Similarly iterate over a fixed count of fields.
Use a static bound instead of computing Nat.log2. Use Nat keys
and signed magnitudes at the check, introducing Int, Fin and
structured vectors in the bridge proof. The reported Int penalty
does not justify a uniform speed multiplier.

For a common computation f evaluated at a concrete argument a,
check once that f a equals a named literal v. In every downstream
closed check pass v explicitly. In the generic bridge rewrite by
the equality. Opacity of the theorem alone does not make calls
of f a use v. Include literal validation on replay. Do not shift
work into the elaborator or invoke a compiler evaluator.

## Rank-by-rank routing

| Existing ranks | Projected ranks | Kernel action |
|---|---|---|
| 1,2,18 | — | K1. Use packed arc lookups and depth four after the first arc. Accumulate the gap and emit by ble. Validate one literal stream per piece. Split through the stream theorem without traversing the long list a second time. |
| 3 | — | K2 or FH. Sum key shifts at width 40 by structural page recursion. Replace the consumer's tree run by histogram equality. Read each key and weight by Nat masking. |
| 4–17,19–20,24–27 | 18–19,23–24,27–28 | K3. Normalize signs outside Nat products. Unroll the four powers, replace mask Fin arguments by the fixed bit tests, and certify a shared point table as below. At degree 28 use geom x 0 = 1. |
| 21–23,28–30 | — | K4. Use one 10320-bit union, four literal masks and one repunit multiplier. Validate the masks once, avoid recursion through 4096 individual bits. Use SS if its literal streams are present. |
| — | 1–5,9,13,17 | DR. Use fixed-width folded Nat remainders after the strict mass test and a literal rear cache per fixed key. Validate that cache once before the K sweep. |
| — | 6–8,10–12,14–16,20–22 | PT and SG. Prepack equal-mode pairs. Validate the coordinate maxima separately from a packed dot, keeping the reset maximum after the sum. Use literal widths with bit-cap guards. |
| — | 25–26,29–30 | ST and TR. Move missing-child selection out of the entry loop. Pass the two selected words once, extracting by shifts and masks. Close each shard against its literal numerator, then sum those literals. |

For the last case with unbounded child components require a field
bound check before packing. A failed bound can fall back to the
scalar computation. The proof that a selected vector of length n
has entry h is Euclidean division at h when h<n and the old zero
default otherwise. Keep the **missing right vector falls back to
the left** rule separate from this zero default.

### Point cache for the pooled checks

Sums.points scans 10⁴ coordinates and stores only positive masses.
For each b store the resulting list in pages. Use radix 16 for
each coordinate and a separately guarded fixed width for the mass.
A clean ownership split is a single theorem per b asserting the
decoded list equals points b in the same order. Check it by kernel
decision. The 1187, 2338 and 1974 records are the counts in
LateMoments2752. Supply the same closed page data to each degree.
Given this equality rewrite wrap on both axes by congruence before
applying the power or moment lemma. If the original points already
reduce once in a shared check, the estimate below can be negative.
No low-bit tag is needed for unpacked small fields. For large pages
use the tagged reader below if the screen warrants it.

### Computed projections

[Lean issue 16088](https://github.com/leanprover/lean4/issues/16088)
concerns equality of applications of computed projections. Its
reported workaround changes an applied alias with a projection in
the body from abbrev to an explicitly reducible def. In these ranks
Arc, Profile, Quad, Grid, Op, Vec and Flags are simple type aliases.
Their presence alone supplies no such diagnosis. Test the affected
consumer first, especially projection chains on a derived bundle
such as ch.2.2.2.wl, or a repeated child lookup in I. Abstract a
projection application with its input as an explicit parameter,
prove the wrapper equation and compare both forms on the same
closed input. Use the reducible def variant only if it reduces
repeated unfolding. No general alias rewrite or credit for the
memory change reported elsewhere.

## Literal audit

[Lean PR 16146](https://github.com/leanprover/lean4/pull/16146)
describes collisions among large Nat literal expressions with
equal low 64 bits. It is a performance concern. No inference about
correctness, project timing or inclusion of a fix in the pinned
toolchain follows from this screen.

Run python3 -I -B docs/reduction/scripts/LowBillLiteral2752.py.
SHA256 0f4de76126027ff77ece878777af68bda3f818d2e0d2cb3e59c49cbc20039a95.
Use the eight H inventory patterns at the LowBillDimensions pins.
The 2018 source files have 18844 hexadecimal occurrences above
64 bits, 18214 distinct values, 48 repeated low-word classes and
1108 distinct values with low word zero. None has all 64 low
bits set. The five extra Alias29Alphabet values are distinct
modulo 2^64. The extra 202 IncompleteArea files add no large hex.
Decimal candidates across both inventories also include 6843
distinct values with zero low word. This lexical scan includes
comments and strings, excludes decimal tokens over 4299 characters
and does not see computed masks or intermediate values. Do not
charge cross-module pairs as simultaneous cache entries.

| Declaration | Distinct large hex | Largest class | Pairs |
|---|---:|---:|---:|
| Uniform2754LateProductData.factors | 1479 | 711 | 252546 |
| LateDirectSixFees.numerator | 66 | 66 | 2145 |
| Uniform2754LateProductEndData.chunkH | 139 | 63 | 1955 |
| LateDirectTables.detailTable | 209 | 27 | 351 |
| LateDirectTables.poolTable | 488 | 4 | 6 |

The six source modules of the named top thirty themselves have no
large hex. In particular the 711-way cluster cannot be attributed
to sum4 or sum5 without a demonstrated dependency. Their poolTable
has only six candidate pairs. Recheck generated PT, DR, K4 and SS
pages. A sequence of masks 2^k−1 at k≥64 collides even if written
using pow. Cache a fixed mask once or use remainder by an already
available base, checking the latter's low words as well.

For factors every one of the 2442 hexadecimal occurrences is a
shift of a mantissa fitting 64 bits. Use (m <<< s), with m odd
for nonzero values and (0,0) for zero. The script verifies equality.
This saves 4657 bytes in expressions, but reducing **all** shifts
inside one check could recreate the original problem. Keep factors
as pairs through indexing, reconstruct only the selected values.

For Tables encode each old page x as 1024x+i for a distinct tag
1…813. All encoded low words differ. To read an old field starting
at bit offset r use the encoded page shifted by r+10 and the
same mask. Division by 1024 first would recover x, hence the
combined shift is exact and avoids reconstructing the entire page.
This costs 1886 extra hex characters. Do not use on an already
replaced bank without recalculating its layout.

## Replay and census

For a single-pass kernel fraction f of the named donor proxies
the two-pass sensitivity is twice f times the original single-pass
saving, assuming identical replay. For f=1/2 this is the old
number. At f=1 the four alternatives are below. Replay is already
included in all projected DR, PT, SG, ST, TR and area rows.
Do not double them again. Repeated launches and import overhead
are separate. The point option charges 70000 B for data and
20000 for proof, and assumes replacing 114 scans by two group
checks at 0.10 CPU s saved per redundant scan per pass, net of
decoding. This is a sensitivity with no observed lower bound.
The literal experiments reserve 10000 B each beyond the lexical
changes and zero time credit. They are alternatives to replacing
the same input streams. All rows use the lead's two-pass rule.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 11.6.4 W17.K1R | 2 | astra-w17 | LowBillKernelPass2752 replaces K1, full kernel | 0 | +18000 | −63.750 |
| 11.6.3 W17.K2R | 2 | astra-w17 | same instead of K2 or FH | 0 | +16000 | −11.228 |
| 11.6.5 W17.K3R | 2 | astra-w17 | same instead of K3 | 0 | +11000 | −96.606 |
| 11.6.4 W17.K4R | 2 | astra-w17 | same instead of K4 | 0 | +19000 | −51.558 |
| 11.6.5 W17.PC | 3 | astra-w17 | point cache, families 4 and 5 | 0 | +90000 | −22.400 |
| 10.7.6.1 W17.OD | 2 | astra-w17 | shifted factors test | 0 | +5343 | 0 |
| 10.7.6.1 W17.TG | 3 | astra-w17 | tagged Tables test | 0 | +11886 | 0 |
| 11.6.3–5 W17.PR | 2 | astra-w17 | computed projection experiment | 0 | +2000 | 0 |
