# Transcription check for frozen Interior quotes

Use InteriorFrozenQuote2752 at 9f6b92bdd98a6b7734ace460fb958102570ada9f
on the generalized traceRate_eq at 9c25b7459d513ccdeb57653c99a0e1a49b4545f8.
Fix membership of the case in the selected cases as an explicit
hypothesis. Membership in the trace fiber gives both the match of
descKey and the equality of traces. Family.toPaths uses univ and
descKey for every source. Thus the member set is identical.

For a draw where the two rates agree, the two onTape recipes agree
and the event predicate is unchanged. Therefore the masses agree.
Otherwise, for any draw rate R, nonzero mass would give the excluded
equality by traceRate_eq followed by congruence of the quote on the
trace equality. Specialize the zero conclusion once to the actual
rate and once to the constant rate. The constant source reduces to
fromTickets at the fixed menu.

The resulting equality preserves both the filter for nonzero mass
and its summand. The code and pair tests are unchanged. This gives
pointwise equality of splitDraw and preserves each support witness
in both directions. In Quoted retain the law, fit, code and price
witness and transport only the TokenSlice draw. There is no new
choice of sampled code, payment or case-dependent global source.
