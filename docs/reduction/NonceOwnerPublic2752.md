# Direct owner calls

Transcription of the classification in ReaderPhysicalPublic2752
at 62e02bb5d. In Installed.DirectGate the common target is

~~~lean
theorem ownerDirect {q : Query} (one : q.1 = 0)
    (tag : w0 q % 256 = 4 ∨ w0 q % 4096 = 1280 ∨ w0 q % 4096 = 1536) :
    Direct q
~~~

Use offer for the first case. Otherwise the low byte is zero and
the next nibble is five or six respectively. Physical.word_zero
and reduction of 2^64 modulo 256 give the same low byte for the
full payload. In particular w0 q differs from three, so apply
classify_of in cls. Expand classifyWords. The first three tests
fail and tag zero succeeds. Both special words have different
residues modulo 4096. The remaining two possible kinds are
bgsOwnerRoot and bgsMerkle. Both have clsK equal to none.

This claim establishes only Direct. In particular permitted alone
does not provide a positive row equality, since its row clause
is conditional. A positive row must use the actual constructor's
position and class.

## Exact rows at the three calls

At the ordinary offer, strengthen Packets.offer_permitted at its
existing hypotheses to row2752 q = some (addr i.val p). Its proof
already constructs this equality by offer_addr and offer_class
before passing to permitted_of_some. At the actual site take i = 0.
The first word is p.1.val times 4096 plus four, and the second is
upperDigits p 0 by the saved position. The low byte is four.

For root and join keep the existing tag, kind and position
hypotheses of Packets.root_permitted and Packets.join_permitted.
The classification equations already proved there yield bgsOwnerRoot
and bgsMerkle. Unfold row2752 and kindRow, then use classify_of.
The height row is absent. The zero tag makes offerWords none.
The remaining term is placeOf bound to posAddr. For a root it is
posAddr applied to w1 modulo 2^48. For a join it is posAddr applied
to w1. Rewrite by the given position and use pos_addr. Keep the
old permission interfaces via permitted_of_some in all three cases.

At Sides.allowed and Live.joinAllowed retain the actual first-word
residues 1280 and 1536 modulo 4096 and the positive row equations.
At OfferAt.allowed retain the low byte and positive row as above.
The packet arity fields are zero by definition. Thus ownerDirect
and the exact row give Ordered.publicAt for each actual call. This
uses no converse of permitted_of_some.
