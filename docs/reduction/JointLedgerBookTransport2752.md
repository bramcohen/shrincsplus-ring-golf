# Book transport for the canonical joint ledger

The canonical ledger takes its local rank tables from the representative
block. The physical source uses the actual block. For the first and second
blocks the indices coincide. For blocks 2 through 7 use representative 2,
and from block 8 onward use representative 8. These are exact cases from
`bookOf`. Block 8 has radix 2025, while the old representative 3 has
radix 1445. These values follow by unfolding `Paths.radix`.

The two equalities in `Uniform2752InteriorJointLedgerBuild` identify the
radix and lookup at the two indices. Cast each rank through the radix
equality. The cast preserves its value. In `digitAt`, the ranks then
address the same lookup word. The digit offset agrees because
`(4 * b + j) % 4 = j % 4` for every block `b` and local offset `j`.
This gives termwise equality of the unresolved masks at every offset.
The rank atom then has the same four mask bits, live indicator and unit
weight. The cast sends the ascending finite rank list to the ascending
finite rank list, so mapping the atom equality gives the same rank-token
list with its ordering and multiplicity intact.

This identity supplies the representative-to-physical substitution
in the rank table and exact tail count. The coverage of concrete
ledger fees by these rank terms still requires the canonical
`RawPaid` proof.

## Canonical mask success

The mask constructor uses exactly the rank-profile input of
`Exact.rankTable`. Its radix condition is definitional. The entering
thresholds 29, 7 and 4 and the exit thresholds 18 and 12 are positive
by their defining cases. The active row count is 1 without support and
5 with support, so it too is positive. The dimensions and bounds here
are exact by unfolding the installed constants.

The plain table uses forced day 0. The four possible day tables use
`i + 1` for `i < 4`. For a forced mode, the only nonzero force in
`modeForceFree` is one plus a remainder modulo 4. Each mask call thus
supplies the day bound of `Exact.rankTable`. Its result is `some`
of the ideal rank table, so the default on the outer mask call loses
no rows. The subsequent `Core.core` fold still needs the separate
431-bit cell guard.

## Exact quiet and loud tail counts

The quiet and loud counts use one fixed exit count in the exact rank
population. Zeroing a mask entry when the required bit is absent
decreases the sum term by term. For a terminal block all the retained
mass is quiet. At an ordinary block the quiet entry is at most the
retained sum, including the zero default outside the list. Quiet plus
the natural-subtraction remainder is exactly the retained sum.

Apply `Exact.conserve` to the unfiltered mask table, then apply
`Exact.tailLaw` at the actual physical block using the rank list
transport above. For radix `n` and forced indicator `f`, the resulting
bound on the combined counts is exactly
`n^(c_in + m_arr + f + 1) * (tailPoly M c_in m_arr).getD c_out 0`.
This caps both colors together for each term of `rawTailStep`.
The term-by-term rational normalization and its aggregation into the
canonical `tailTotal` remain separate steps.

## Denominator of one tail occurrence

Let `e = c_in + m_arr + f`, where `f` is the indicator of a
nonzero forced day. The raw tail denominator is
`n * (16*n)^e * (2*b_core*u_core)^m_arr * m_arr! * (2^88)^4`.
Multiplying by the integer entering scale `16^(c_in - T.k)` gives
`n^(e+1) * tailDiv coreK T c_in m_arr f * (2^88)^4` by distributing
the power of the product. These are exact identities of natural
numbers, and the entering scale uses truncated subtraction.

Inside the canonical outer range, the entering count is at most 28
and at most `T.before`. In the inner range `m_arr + f ≤ 14`,
including the singleton zero-arrival branch without support.
The cases on the actual block imply the shape required by
`Exact.tailDivides`. Hence the actual occurrence denominator
`tailDiv` divides the installed mass, an exact requirement of the
integer tail cell. The separate factor `n^(e+1)` counts the rank
tickets and belongs to the raw transition scaling.
