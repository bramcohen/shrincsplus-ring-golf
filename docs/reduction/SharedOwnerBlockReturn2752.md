# Compose block receipts through the Owner terminal return

Keep a physical receipt that contains an endpoint, a permitted
`GoodBlocks` tape to that endpoint, and its charge bounded by the
given block allowance. A terminal success satisfies the caller's
predicate. A terminal retry carries the existing retry-cut witness
and the lower, table-count, and retained-memory frames. The model
lane is used to prove which exit the physical lane reaches.

An ordinary prefix extends the receipt by zero blocks. A priced
prefix of b blocks extends a receipt of allowance B to one of
allowance b+B. Compose the tapes at their common state. On the retry
branch compose each of the three frames with the corresponding prefix
frame. The terminal receipt is useful even before it is installed in
the full search induction because its block estimate is tied to the
same terminal execution.

At a Ready Owner offer apply `Ready.goodTotalBlocks` to both lanes.
`OfferAgreement.paired` gives two simultaneous retry cuts, two
selected statuses, or two resumptions. A retry or selection is a
terminal tape of one block. In the resume branch use the exact
debit to invoke the caller's continuation with one fewer offer slot,
then prepend the one-block offer tape. Any lower and retained
frames needed by that prepend come from the same callback witness.
The selection predicate still comes from the existing typed return
argument, which consumes the paired exact callback results.
