# Second source audit of receipt order and builder agreement

RA-23 covers two declarations at `e6291aba1d). Both are
**SOUND as conditional local contracts** on source inspection.

## R.13.8.2 — Receipt.At.orders

The declaration in `ReaderReceiptOrders2752` is in
`Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source`.
Its two `At` premises use the same source `s` and key `q`.
The trials, messages, and signatures may differ. The result is

```lean
PaidOrder l.x ∧ PaidOrder r.x ∧ l.Shared r ∧ l.x.rowIndex = r.x.rowIndex
```

Each `PaidOrder` comes from the paid offer in its own receipt.
`Receipt.At.shared` reads the same salt and word from the common
key and the same roots from the common source. The two digest
equalities then identify the accepted subtype values and their
places. This determines the row index because
`Paid.rowIndex x = ownerRow x.a (profile x.p)`. Rewriting by the
shared word and place gives the final equality. No equality of
the two trials or messages is used. Both receipt instances are
inputs to this theorem. Producing them for the intended reader
family is a separate obligation.

The pinned declaration has an axiom print. The file was absent
from the bundle snapshot inspected in this audit, so any bundle
probe must include the supplier.

## R.13.8.6 — builderAcross

The declaration `builderAcross` in
`Uniform2752NonceBuilderAcross` compares the installed source
words of two builders. It assumes both builder runs, their
respective seed equations, the same first tree index with its
range bound, coefficient agreement to one raw table `r`, and
both schedules against one reference `H`. Its result is equality
at `source f k` for `f < leaves l` and `k < 9`.

`Builder.sourceResult` selects the actual leaf for each `f`
and relates the retained source word to that leaf's output.
`leafFacts` recovers the polynomial coefficient input and
recorded chain start, then uses `via` with the scheduled reads
to relate every endpoint to
`reference r H l tree f`. The tree-index equality ensures both
runs use the same reference. The seed equations and `CoeffAt`
premises allow distinct secrets and hashes while still selecting
the specified coefficients in `r`. The source-word mapping
`LowerLeaf.source_off` picks one of three word offsets of the
appropriate endpoint. Both endpoints are projections of the
same reference, yielding equality at the installed word.

The proof does not use the optional intermediate-mark consequence
of `leafFacts`, so the public agreement has no
`difference l s = 0` hypothesis. It does require the two
`Scheduled r H …` premises over the named query list. Constructing
these schedules for the intended population is a separate step.
The declaration has an axiom print and its module blob is
unchanged in the inspected bundle.

Both verdicts are independent source audits. Kernel and axiom
output were not checked here.
