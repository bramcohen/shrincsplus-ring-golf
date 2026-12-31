# Comparing central source passes with the census

Use a single manifest of paths and exact source bytes for each
experiment. Keep the roots, packaging policy and required entry
point fixed. If a pass removes a file include its original size
in the starting total. Include any new helper or header in the
ending total. Record the order and intermediate totals even for a
pass that increases the size.

## Combining passes

For a baseline size a and successive sizes b, c, d, e the signed
deltas add by cancellation. The following statement uses byte
counts cast to integers before subtraction.

~~~lean
theorem pass_sum (a b c d e : ℤ) :
    (b - a) + (c - b) + (d - c) + (e - d) = e - a
~~~

Each intermediate size appears once positively and once negatively.
For two passes tested separately, let b and c instead be their
isolated outputs, and e the ordered combined output. The amount to
add to the two isolated deltas is e − b − c + a. This need not be
zero. For example when a deleted declaration contains the only
occurrences of a long identifier, the saving from shortening that
name disappears after deletion. For sizes 100, 60, 90 and 60 the
correction is +10 B. A combined total cannot be recovered from
the first three sizes in general.

## Overlap screen before the central measurements

Retain the existing MIN flags of StepCensus2752 at 2791bfb65.
For a run that also removes dead declarations or inlines a single
use, withhold the following additional estimates pending a common
measurement. These are candidate overlaps. No claim is made that
an automated pass will perform the structural edits.

| Group | Already flagged B | Further rows to withhold | Further B |
|---|---:|---|---:|
| Base | 2,585,501 | 10.8.8, 45, 50, 55, 58, 59 under 10.8 | 890,481 |
| Signer | 765,950 | 10.10.46 | 242,769 |

The additional base amount is 569136 + 114345 + 50000 + 35000 +
14000 + 108000. It covers pruning, unused expected lists, terminal
proofs, profiling commands, the two Alt omissions and MorePairs.
The signer bypass can change both reachability and the set of
single-use declarations. The import pass also shares the scope of
W2.24–26 and W22.I1–2. Narrow Mathlib experiments W22.I3, I6–8
and I12 need their own client and timing checks after that pass.
Exclude alternate bypass and terminal proposals on the same files.
For name shortening retain the existing flags including W21.70
and W21.72. Remeasure shared combinators after inlining if either
pass changes their callers.

The two scenarios give the same conditional starting size after
these exclusions.

    43,435,233 + 2,585,501 + 890,481 = 46,911,215
    42,426,514 + 2,585,501 + 890,481 + 765,950 + 242,769 = 46,911,215

The equality follows because all nine signer changes are withheld.
The resulting gap to 33,554,432 is 13,356,783 B before additional
suppliers. For any measured saving s and additional cost u the
arithmetic screen on this exact scenario is

~~~lean
theorem pass_gap (s u : ℤ) :
    46911215 + u - s ≤ 33554432 ↔ 13356783 + u ≤ s
~~~

Add s and subtract 33554432 on both sides. A result on a different
closure cannot fill in s. In that case report the pass deltas on
their measured closure separately. Even a successful size screen
leaves the file limits, checking time, peak and replay to verify.
