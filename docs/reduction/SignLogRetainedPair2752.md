# Read the callback pair in the retained result

Strengthen SelectedUpper by retaining UpperOffer.Pair at callback
input v. At the successful pairedTurn the RootHit.pair proof is
already available. The jump into the callback keeps all registers,
including x17 and x18, hence both Entry bounds hold at v.

Completed restores those two registers by its snapshot. The bounds
put each base at or above 0xc0000 and base+32 at or below 2^24.
Thus the addresses base and base+8 cannot wrap, avoid the callback
spill, the hash window and digit and counter cells, and are not
0x2008. Completed.frame preserves exactly the four words composing
callbackPair. Hence callbackPair of the result is callbackPair v.

Consequently use s for C(0), and the first states in the prior's
zero, one and two stages for C(1), C(2), C(3). These states are
determined by r. UpperDraw on the successful inputs transports
to the results by the pair equality. The creation table now needs
neither an independent array of callbacks nor any hypothesis on
the draw. Later column proofs can still use Completed at these
same result states.
