# Exact blocks and offer credit through the native Owner callback

A Ready Owner offer has positive credit, so the branch around
the callback is excluded. Preserve the exact one-block tape from
the existing `enterGood` proof. There are 39 ordinary instructions
followed by the single HASH at 0x2130. At that instruction
`Called.packet_run` identifies `hashInput` with
`Stores.OwnerOffer.query` at the original Ready state. That query
is a `mkQuery 1`, and `OfferAt.allowed` proves permission for
the same query.

The capped post-HASH decode and comparison in `Ready.goodBody`
are ordinary. So are the selected, retry and refusal-cap return
instructions in `Ready.goodTotal`. Append these empty tapes to
the original one-block receipt; keep all previous endpoint and
cycle conclusions as projections.

The ordinary callback outcomes have `Done.debit`. The refusal
cap path instead has `Returned.debit` just before its last
17 instructions, and `dryRefused` leaves memory unchanged.
Thus both paths have endpoint credit exactly one less, using
positive input credit to turn the bit-vector subtraction into
natural subtraction. The equality concerns the offer credit
and is independent of whether a match was screened in.

This local theorem can supply both the root bucket resume
induction and the terminal charge. The bucket scan, root jump,
and reload must separately contribute empty tapes.
