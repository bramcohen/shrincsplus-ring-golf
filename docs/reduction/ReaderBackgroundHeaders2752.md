# Reduce the installed optional-word tests to four header bytes

Fix the actual ordinary menu of a paid copy, its table function h,
and an arbitrary history and query q. Write b for the low header
byte. If b is outside {0,4,231}, the optional answer of the ordinary
schema is exactly `some (h q)`.

Indeed, `deepAt_some` and `deep_low` would force b = 231 from a
successful deep decode. The recorded cells require low byte 0,
4 or 231 by `Physical.recorded_low`; upper cells require 0 or 4
by `Physical.upper_low` on `actualUpper d.keep`. Thus
`gate_none_low` rules out a gate lookup. Unfold `rule` with
the absent deep decode. If `Form q`, the answer is already the
background of `base S h`, which is h. Otherwise use `gateOther`
and the absent gate. This includes low bytes 1 and 2 even when
the form branch is taken.

For two copies of the same tag, `MemberAlignment` gives equality
of their cleaned tables. If q is outside D their `ordinaryHash`
values have the same default. If q is in D, low byte other than 3
means the message clearing does not change this cell. Low byte
other than 231 means no `ringQuery r` equals q, since ring cells
have low byte 231. Hence the quarter mask also leaves the cell
unchanged, and equality of the cleaned tables gives equality of
the two ordinary hash values.

Combining the two arguments, at any unframed nonpadding query
outside low bytes {0,3,4,231}, all occurrences of a visible key
have the same optional result. The comparison needs only equal
tags. It holds for every prior history and every current tape.
Consequently instances of `UniqueAt OptionalWordAt` outside these
four bytes are discharged by the installed menu and member
alignment. Use `compatible_iff` directly to discharge the
corresponding `WordAt` requirements even on families restricted
to a subset of tapes. On the full tagged grid the equivalence in
ReaderTapeReplacement2752 also reduces the remaining four classes
to exact optional equality.

This extends the padding argument. Padding is still a forced
desk coordinate. Genuine framed messages still use the posterior
selector. The remaining low-byte 3 class consists of unframed
queries. To discharge it from the same approach would require
agreement of the raw tables on those cells, since `cleanTab`
clears the entire low-byte 3 class. The recorded/upper and ring
gate cases at 0, 4 and 231 retain their separate visibility and
presence obligations. Sign replies, action fees and marks are
unaffected by this reduction.
