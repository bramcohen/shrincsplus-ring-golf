# Banked issuance and cover consumers of the stopped signer

Separate the retained scan induction from its paid supplier. The scan
state is still `ScanKept` with a bank tied to the original `tree`.
The paid path must provide exactly the old continuation at every actual
payment, including the same signing salt, index, history and packet key.

## Paid continuation interface

Use the result of `PaidKept.issuePath` as an explicit function input:

```lean
∀ {x : A5.Paid}, A5.PaidKept x →
  Issued.Path x.h image True (fun s =>
    KeptReady x.entry x.tree x.h (Signer.TopTokens.mark x.roots)
      (x.i+1) (x.j+1) s ∨
    HaltResult x.entry x.h x.m (packetKey x.h x.roots) x.n s) x.t
```

The first result supplies a renewed retained scan after a paid failure.
The second supplies the physical output and its salt and acceptance
witness. These results cannot be replaced by a resource bound alone.

## Issuance induction

Move the original `readyKept` and parameterize `loopKept` by the paid
function. Every step up to payment uses its original proof. In detail,
the impossible closed scan contradicts `Active`. At a live scan the
displayed `nonce_index` identifies the requested salt hash with the
installed index. `dispatchKept` then returns a skip, a closed state, or
the selected paid state. For a skip, increment `i` and keep `j` and its
bank. For a closed state, apply the original `rejectPath`. For a payment,
construct the same `Paid` and `PaidKept` from the dispatcher and invoke
the function above. In the continued branch use `i+1 = 2^25-n` and
`j+1 = 15-k`. In the halt branch use `x.n=n` and the original
`suffix_of_salt` to finish `output`. The true slot counts come from the
existing paid state, including its returned bank.

Apply `Returned.initialIssue` from `SignLogRetainedStop2752` to initialize
this loop. Compose the actual `startup` arrival with the empty kept
scan. This yields the hit premise of `statementOfTopTrace`. The legacy
`loopKept` and `signingOfReturned` are the instances using
`PaidKept.issuePath`.

`SignLogRetainedDispatch2752` uses `KeptSteps.direct_exact`,
`KeptSteps.marked_exact` and the retained bank operations, so its narrow
provider is `SignLogRetainedBankSteps2752`. The existing broad
`SignLogRetainedSearch2752` import can become direct in
`SignLogRetainedPayment2752`, whose proof actually uses `ownerSelected`.
This keeps the unmodified dispatcher and refusal proofs available to
both clients without requiring the old selected proof for the new loop.

## Actual cover

Use the same `top_trace_returned` witness for a real pair, and assume the
exact `SelectedKept` supplier for `Returned`, `OwnerStartup`, and `Started`.
For the callback of `ret.stopsOfPaid pair`, first apply that supplier,
then `paidOfSelectedKept` at the same started state. The resulting
`PaidProgressKept` makes the original missing-output contradiction
available with the original limits. Apply `CapActualCover.ofStopped`
pointwise to obtain the cover for `SignerLog.sub` and `visit`.

The actual selected and paid issuance suppliers remain separate inputs.
Both must describe the same installed scan. The module boundaries above
permit the new supplier to be checked without importing the old proof
that it is intended to replace.
