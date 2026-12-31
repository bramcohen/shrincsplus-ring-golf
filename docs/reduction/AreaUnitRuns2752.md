# One packed product per equal run of area units

A G6.2 time option using the width schedules in
AreaVariableWidth2752. Replace only Sweep.digitSum. For a row
with n entries and S digits each, let X be the gathered word
and U the units word. Let u_b be digit b of U at width w,
and R=ones (S·w) n. Scan the S digits once, retaining each
maximal constant interval [a,b) with value u>0. Add

    u · (X AND ((((1 << ((b−a)·w)) − 1) << (a·w)) · R))

for that interval. Use the same accumulator, rounding and
prefix calculation as the original sweep.

## Equality of natural numbers

Assume w,S positive. The integer mask for [a,b) marks exactly
the bits in [w(iS+a),w(iS+b)) for i<n, because the repeated
copies in the multiplication by R are disjoint. Hence it is
the disjoint union of the masks for the individual digits.
For disjoint masks M and N, masking X by their union gives
(X AND M)+(X AND N), by bitwise extensionality and the
absence of shared one bits. Induct on b−a and distribute u.
The displayed contribution equals the old sum on [a,b).
Zero intervals contribute zero. The scan invariant after
processing a prefix is that the accumulator plus the pending
constant interval equals the old contribution of the prefix.
Extending an equal interval maintains it by the mask identity,
and flushing on a change or at the end gives the full sum.

This is equality before the fee multiplication and shift.
No assumptions about the input digit sizes or resulting carries
are required for the replacement itself. The old size and unit
guards remain in force. Induction on run now gives identical
states and identical outputs.

## Counts and sensitivity

Run `python3 -I -B docs/reduction/scripts/AreaUnitRuns2752.py`.
It regenerates both node tables per length, indexes by the
actual level and cyclic distance and counts both sides.
The groups use their actual widths also in the short first
group. SHA256 of stdout
`7bcd979b757abf92d43df7a906c386936cf2d6adf1e97d90583d1d9609f508ba`.

| Schedule | Digit products | Nonzero digits | Nonzero runs |
|---|---:|---:|---:|
| Aligned | 29288140 | 20098748 | 13626908 |
| Variable 150 | 30315612 | 20806516 | 13987296 |
| Variable 300 | 29360924 | 20151108 | 13632236 |

For Variable 150 this omits 16328316 large masking and
multiplication steps. Neutral 0 μG and +14000 B for a scan
and proof. At 40 μs saved per omission and 10 μs extra per
digit for detection, save 349.97652 s. The 40 μs is below
half the 104 μs marginal per digit-row in AreaBlocks.
If only 25 μs is saved and scanning adds 20 μs per digit,
the change instead costs 198.10434 s. Medium proof risk,
high time risk. Use only with the original digit loop and
a measured comparison, excluding any overlapping mask
optimization. No source saving claimed.
