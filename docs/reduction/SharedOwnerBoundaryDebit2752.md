# Local production receipts at Owner search boundaries

For a live boundary with machine state s, inventory c and hot set L,
write its remaining block credit as

    slotCredit h s c + blockCredit L + slots s.

This is a second index on the existing strong induction over the
instruction rank. A local path to the next boundary needs its own
permitted tape, a block basis k for that tape, and the inequality

    nextBlockCredit + k ≤ currentBlockCredit.

Both inputs and the endpoint refer to the same machine execution.

For a tip append, use the existing exact tape at `Book.tipRun`.
The finish witness supplies `Update s u j 1` and the pre-call
room. Thus `slotCredit_debit` pays the final tip HASH. The exact
new hot set pays the other blocks by the returned cache equation.
The owner counter is unchanged by `OwnerWalk.left.quiet.number`.
The fresh boundary at the suspended parent has exactly this same
inventory, cache and counter. The six-instruction entry test has
an empty tape and leaves the capacity and counter unchanged.

For a deep matched internal pair, `MatchedRow.run` exposes a
singleton `[OwnerMatched.request s]`. It is a one-block query
by `TopHash.packet`. The `Returned.update` is the corresponding
unit update. Cache and offer counter are unchanged. The existing
proof of permitted input applies directly to that singleton.
The resulting debit equals one for the parent boundary.

For the indexed child (frame two or three), `childEntry` exposes
the same singleton with one block. It leaves END unchanged until
the physical bucket commit. Retain that receipt through
`Context.indexed`. The head update and accepted pointer write have
empty tapes. On acceptance their eventual `IndexedPair.left.update`
pays the one block from the inventory. On capacity exit after the
HASH, use availability at the original child to charge one from
the slot credit without requiring an append in the terminal state.
This detail rules out inferring the number of queries from the END
delta alone: an indexed child may HASH and then reach a full bucket.

Apply these equations only to physical sites witnessed by the
existing run. An ordinary scanner with stable inventory pays zero.
Root offers and their terminal outcomes require their own separate
counter receipt.
