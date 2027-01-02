# One producer for the two late banks

This is the implementation argument for the bank step of
[LateLeastFrame2752](LateLeastFrame2752.md). Use the four existing
computable definitions at the checker boundary. There is no need to
port the external polynomial implementation into the submission.

## Statement

For each query of Bank.column, Sums.test or TermRows.test in the
installed checks, let a be the right input to the relevant price
comparison before rounding (the rate demanded of the table). The
schedule below visits its address (table, position, s) exactly once
and emits the least code covering a. This includes demands of zero.
Remaining addresses default to zero. Here the domain is the set of
distinct checks, independent of how often a theorem is used.

## Injection and evaluation order

In each prefix fine row emit four flags 2i+o times two tag choices.
At f=0 use i=false only and k=0..28. At f=1..5 the rank for fixed
j=k+e+l varies through the consecutive interval starting at
j(j+1)(j+2)/6 and ending immediately before (j+1)(j+2)(j+3)/6.
Indeed the offsets tri(d)+e for d=e+l are disjoint adjacent intervals
of lengths 1 through j+1. Thus the 286 slots per family suffice
through j=10. In a terminal fine family use 4(tri(d)+e)+k with
k<4, k+d≤8 and only the four flag choices. This fits the separate
1740-slot family. In pool use tri(j)+k for all families, flags
2i+o for 1..5 and just 2i for 6..9. As j≤28 the stride is 435.
The bases and strides of LateDirectBank.fine and pool now give
injection by successive remainder and quotient. The maximum over
demands per address therefore reduces to one evaluation.

Hoist the following computations out of every k,s loop. Consume the
actual digits, retaining both endpoints of each integer interval.

| Producer | Distinct inputs | Evaluations |
|---|---|---:|
| Box.eval | 16, block zero, e=l=0, false, o, t | 6 |
| Ten.eval | five families, 66 splits, i,o,t | 3960 |
| Sums.boundPair | five families, 29 degrees, i,o | 580 |
| Atoms.record | three families, 45 splits, i,o,sign | 1080 |

Box and Ten yield words. Slice first by k, then s, with the strides
in Bank.digit. For each split retain the three tags until the fine
row has used tag zero and the sum of one and two. Before discarding
family five's output-true digits, use the same three for TermRows.last
on k+e+l≤8. This is why the fourth terminal family adds no calls.
For the other three use the two records with **their own bases**,
subtracting negative from positive after extraction in Nat.
For every terminal family add choose(d,e) times each output to a
scratch sum at (i,k,d,s), also emitting the unmerged fine entries
when k<4. Finish all e before rounding the sum. For Sums use its
own base R and row stride 29. The identity

    floor(floor(Z/R^a)/R^b) = floor(Z/R^(a+b))

for positive R and base-R truncation justifies successive divisions.
For R=1 all digits are zero. Consequently the schedule produces the
same arguments as the three checkers, even when a raw packed
polynomial is zero. The 5626 counts are calls at these interfaces,
not costs of their internal loops.

## Reification and size test

An emitter may choose physical body order freely. Write each
nonempty hull once with its actual offset. Reject offset or digit
overflow. The RT-14b experiment uses 13636 fine and 9060 pool header
positions, spanning 286360 scalar demands. All other installed
headers have empty rows. The active position counts include visits
whose entire demand is zero. Keeping dense headers costs nothing in
the submitted data when they are regenerated.

One approach uses a single evaluated natural containing both tables
in fixed-width segments, then an evaluated extraction per old leaf.
For the observed sizes the unpadded total is 4740491 bits. Use
155 and 149 leaves for fine, 62 and 447 for pool, at 256 fields per
leaf. Check lengths before concatenating. Failure should emit a
failing guard, never a truncated table. Evaluate the aggregate once
in a named definition, so each extraction only reads the literal.
Keep the old splits and kernel tests. A depth-balanced lookup tree
with 813 leaves has 809 internal nodes across the four functions.
At a provisional 64 source bytes per leaf and 32 per branch, this
part costs 77920 bytes before packing. Charge this to the staging
allowance already in LateLeastPrice2752. This is a template budget,
not a measured source or checker size. The big literal, evaluation
sharing, compile time, and memory of individual polynomial calls
are open Lean risks. If the aggregate is too large, segment by
producer family, keeping the fourth terminal family with family five.

Run python3 -I -B docs/reduction/scripts/LateLeastBatch2752.py.
SHA-256 of stdout is
fac035d3c15a7fa23156bf35c3922b4b874e781dba7be6a91cd24070b4540b1c.
It checks the injection and coverage of installed nonempty rows.
It does not evaluate any Lean term. The separate external coefficient
replay is in [LateLeastRates2752](LateLeastRates2752.md).
