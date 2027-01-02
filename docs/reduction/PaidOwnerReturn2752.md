# Physical paid owner return or halt

The lower trace ends on the HT0 success path with the exact HT0
handoff and its ordinary reveal into the ring. The owner receipts
then supply a classified run from the ring to a zero report or a
selected report. This note puts both ends in the same type as the
lower trace.

At `firstSeeksWithRows`, the `Front.pre` path goes from the HT0
endpoint into the ring, at the fixed reveal-plus-advance length.
The ordinary run retained in the lower chain has that same length.
A `Prefix` alone can be replayed under the false stop predicate:
evaluate its endpoint and instruction-count equation at continuation
fuel zero and apply the first component of `Issue.less_stops`. This
is the prefix-only part of the lemma in FirstPaidCut2752. Use it for
`Front.pre`. The two resulting false-stop prefixes from the same
start and fuel have the same final state by applying their equations
at continuation fuel zero and projecting the state. Thus the quiet
path ends at the actual ring state of the receipt.

From the ring use `Front.receipts`. Its left path is `good`, so the
trace becomes a query span by dropping the address restriction and
keeping first word different from three. On selection,
`AtSelection.offer` and `PathWire.Selected.witness` give the
existing typing constructor at exactly the selected state. Apply
`packed` there. Concatenate its empty query list. The terminal
condition `issued terminal = true` implies the halt ECALL operands
by the definition of `issued`. Keep the physical halt state for
the later fuel and query-list argument.

On retry, `zeroCaller` applied to the left receipt's exact
49-step retry cut identifies the row and zero status at the owner
caller. Use the ring frame and the receipt's count/memory frame
to obtain `LogCap.Back` at that caller, as in `tracedRingSplit`.
Compose `Front.topBank` followed by the receipt's `Kept` with
the original `BankFrom x.tree x.old`. This is the bank required
by `Back.zero_kept_steps`, which appends the ordinary failure
and reaches the scan cut or rejection entry.
No model-side call list is used for the actual query span.

Finally, `physicalLaunchGoal` gives an ordinary run from `x.t`
to the first actual HT2 request, using the bank at `x.old`.
Append `paidLowerTrace`; on its ring arm append the quiet ring
handoff and the owner proof above. Thus from `x.t` there is a
classified physical trace reaching either `RetryCutWithBank` or
a physical halt. This theorem is conditional on the concrete
`Paid` witness and installed bank at its original scan; it does
not by itself supply that witness at the abstract cut.
