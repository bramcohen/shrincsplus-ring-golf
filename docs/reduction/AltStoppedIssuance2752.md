# Installed issuance split at the stopped top trace

Keep `SignerLog.CapIssue.Statement` on `SignerLog.sub`, with the original
wire, `Issued.SplitSalt.ask`, `accepts`, fuel `2^25` and fifteen paid slots.
Use the original keygen proof to relate the emitted `pk` to the packet key.
The two possible top-tree results have distinct physical continuations.

## Miss

Assume `evalWithAnswerFn h (root scanFull sk) = none`. Apply
`Price.top_call_trace_with_boot sk m h`. The evaluator equality is also
`evalWithAnswerFn h (Price.topTree sk) = none` by unfolding `topTree`.
The returned miss field gives `t.getReg .x10 = 0` at the same state `t`
whose PC is `0x1010`. Its `Path.observed` is the exact `Prefix` from
`Signer.Entry.treeState (initialState sub .sign (sk,m))` on `image`.
Use `CapIssue.top_miss path.observed pc zero`. This inserts the four
installed entry steps and produces `TopMiss (tailEntry sk m) h`. It uses
the actual terminal path and zero flag together. No numeric walk bound
or success-register reasoning is required in this arm.

Construct `Boot (initialState sub .sign (sk,m)) h (fun _ _ => False)`
by its miss constructor and call `CapIssue.signing` on `boot.path`.
The continuation hypothesis eliminates by its false premise. The result
is `Issued.Signing` for the unchanged message, key, query, and acceptance
predicate.

## Hit

Assume `evalWithAnswerFn h (root scanFull sk) = some p`. By
`BootProof.top_trace_returned`, take `t` with
`BootProof.Returned sk m h p t`. This is the same state used by the
ordered trace. From `KeygenTie.tie sk`, its budget fit and the actual
keygen output, `pair_key` identifies `pk` with `packetKey h p`.
The remaining premise is the existing `statementOfReturned` success
interface:

```lean
∀ {sk : SecretKey} {m : Message} {h : Hash} {p : Node × Node}
    {t : MachineState},
  BootProof.Returned sk m h p t →
  evalWithAnswerFn h (Top.root Top.scanFull sk) = some p →
  Issued.Signing sub wire h sk m (Issued.SplitSalt.ask m)
    (accepts h m (packetKey h p)) (2^25) 15
```

Apply that premise after rewriting the packet key. The theorem formed
by the two arms has the same `Statement` conclusion as
`SignLogS11Outer2752.statementOfReturned`. It can use the thin
`SignLogCapIssueMiss2752.top_miss` and the shared top return instead of
importing `SignLogS11Miss2752.outerMiss` and
`SignLogA5Actual2752.topAgreement`.

The hit premise still needs the banked launch, the retry invariant, and
physical successful `SelectedAt` evidence. This split discharges the
outer machine path and key alignment only. Any consumer replacing the
existing installed theorem must supply the hit premise for every real
pair, with no changes to the selected owner, image or acceptance check.
