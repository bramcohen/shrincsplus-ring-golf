# Ordered query lists of the physical paid rows

The transition argument in PaidCutTrace2752 needs the executed queries of
the paid continuation at the same endpoints as the handoffs. Two existing
developments already establish the key query facts locally.

## Lower rows

Keep the public statement `LowerReturns` and add `LowerReturnsTraced`.
The latter has the same inputs, including the oracle `f` of the row,
and the same output witnesses `t, i, qs`. Add
`TracePrefix f (stop l) s t i qs` alongside the existing machine prefix.
Here `s` is the installed request state, after any ordinary reveal.
The theorem projecting back to `LowerReturns` erases this one conjunct.

In `lowerReturnsOfRecords`, `Builder.path` provides both prefixes to the
builder exit with query list `qs`. The setup obtained from
`Builder.setupSeek` is quiet at exactly the witnessed step count. The
`FinishRun.path` on the physical caller supplies both prefixes to
the report state with list `rs`. Concatenate the three prefixes with
their original step counts. The resulting ordered list is
`qs ++ ([] ++ rs) = qs ++ rs`. This is the list passed to
`allowJoin allow ok` and to the record comparison at that same report
state. The arithmetic, the report and the preservation fields of the
existing proof are untouched. Specialize the result using
`recordBounds x.p l`, as in the previous concrete supplier.
This proves non-3 for every query between the physical request and
report for any supplied launch and entry.

## Owner from the physical ring entry

Use `Front.receipts` from R9aPaymentReturn2752. Its `receiptBudget` already
has `good` on the actual left execution as well as the right model. It
starts the actual prefix at the ring state, after the 359-step handoff
from the HT0 cut. Keep the left proof and ignore the right proof in this
projection.

On selection, unpack `AtSelection` and use the typing field of its
`ChosenOffer` (or take the existing selected-offer witness and build the
same `Typed` proof used in `ReturnedOffer.pairedHit`). At the selected
endpoint `packed` gives a quiet prefix to the physical halt ECALL of at
most 84,845 steps. Compose `good` with that quiet prefix. The receipt
charges those steps on the left already. On retry, `ownerCut` gives a
quiet `k-45` step suffix to the scan-log entry at PC `0x8ce8`. Again
compose `good` and use the budget on the left. Both branches give
`finished x.h ownerStop (.leaf x.p)` from the actual ring state.
The result classifies every query in its list by `permitted`, whose
first conjunct excludes first word `3`.

The owner lemma ends at its log entry or halt ECALL. The eventual
scan-cut endpoint still uses the counted return path after a caller
zero and the corresponding quiet suffix, or closure at the successful
halt. A physical trace for the 359-step handoff into the ring is also
needed when assembling from the HT0 request. The two lemmas here keep
the list and execution endpoint together on the portions they certify.
