# R.13.6.2.u9 and CERT.ASM.u15 — seeded counts

The reader proof needs two different counts on the **same** replay.
The first pays for events at fresh requests. The second bounds launches
that the reader misses. Choosing a different replay for each count would
leave the certificate application unjustified.

These are conditional arguments. The Lean names refer to the unit
sources recorded in [the coordination issue](https://github.com/bramcohen/shrincsplus-ring-golf/issues/604#issuecomment-8305021241).
Compilation and the final axiom check remain open.

## Reading guide

| Obligation | Test | Strength |
| --- | --- | --- |
| Deep and quarter requests | Equal sizes for all observed-word fibers at fixed offer | Equivalent to reversible moves |
| [Middle requests](ReaderMiddleQuota2752.md) | Match source and destination counts for each pair of words | Equivalent with the same labeling and exclusions |
| [Upper requests](ReaderWinnerQuota2752.md) | Divide the offer count by the alphabet size before multiplying by the accepted count | Equivalent to the edit condition |
| [Shared answer tables](ReaderSevenTags2752.md) | Split the allowance over visible tags | Equivalent to the allocation condition |
| [Single-answer replacement](ReaderSevenExchange2752.md) | Bound recovered weight by the weight losing its last witness | Necessary at the minimum |
| [Fractional rows](ReaderSevenFractional2752.md) | Charge each copy for its uncovered fraction | Sufficient for the allocation condition |

For the last three rows a copy represents all launches mapping to one
seeded member and suffix tape. Its weight is the number of those
launches. A key pairs a visible tag with a desk key. An edge joins a
copy to a key and an answer when that answer is eligible there. Selecting
the answer covers every incident copy. A terminal signal already covers
its copy without selecting an answer.

## Approach

Use equal observed-word fiber sizes for the installed deep and quarter
offers. Combine this exact edit criterion with ReaderMiddleQuota2752
and ReaderWinnerQuota2752 on the replay used by ReaderSevenFractional2752.

## Estimate

Estimated scope is a finite equivalence, the installed count interface
and its certificate corollary. The exact constants, measured by reading
certificate_of_allocation and SevenFractional, are Q ≥ 380724,
Q − 2 ≤ 2^127 and certificate index 502029. The row-seven test still
uses the entire 6 (Q − 6) M allowance, with M the installed population
cardinality. There are no additional fees.

## Worked argument

For each possible observed word x let F(x) be the rows with the fixed
offer and observation x. A rewrite from x to y is injective on F(x)
because the reverse rewrite recovers its input. Applying this in both
directions gives equal cardinalities. Conversely fix one word a and
choose a bijection from each F(x) to F(a). To move a row from x to y,
apply the first bijection then invert the second. Outside F(x) use
the identity. In the reverse direction the two intermediate maps
cancel. This works even if all fibers are empty.

Apply this separately to every fresh deep and quarter request. The
middle word-pair and upper quota equivalences then reconstruct exactly
the three components of SeededEdits. At replayOfRows obtain the
allocation via seven_allocation_of_fractional and pass these two
conclusions to certificate_of_allocation. All tests use the very same
dependent replay, including the release policy and completeness proof.

The deep and quarter counts, middle assignments and counts, upper
classification and counts, fractional test, inputs and policy, occupied
widths and tails, and ledger tests all remain gaps.
