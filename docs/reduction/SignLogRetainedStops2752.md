# Stopping from the retained signer scan

The source boundary is the certificate assembly at
`f490388a8905af3ce8f8badea8637b0502dc5871`. The goal on
the signer side is the conclusion of `BootProof.Returned.stops`
for the installed `sub`, `visit`, and `tailEntry`. In particular,
the driver still passes the physical `mark p` returned by the
root scan to `jobPhys`. The proposed empty-mask reader comparison
is a separate certificate premise. It does not supply a signer
scan state, and the signer proof does not establish that comparison.

The certificate at this pin concludes
`ShrincsGolf.Certificate images2752 502029`, and its image root
proves `images2752.sizes.signature = 2752`. The following
replacement uses the same signer image and reduction parameters.
It changes which physical execution facts supply the stopped case.

## Interface to the selected visit

Fix `ret : BootProof.Returned sk m h p tree` and
`pair : evalWithAnswerFn h (root scanFull sk) = some p`. The
stopped proof can take this supplier:

```lean
OwnerStartup sk m h →
Started sk m h (evalWithAnswerFn h (startup sk m)) →
PaidProgressKept (tailEntry sk m) tree h (mark p) (visit sk m)
```

A supplier of `SelectedKept (tailEntry sk m) tree
(evalWithAnswerFn h (startup sk m)) h (mark p)` gives the last
line through `paidOfSelectedKept`. The supplier must use the
same root pair, tree, and startup. In particular, every failed
visit must provide `BankFrom tree (runPrefix h w f).1` as
well as `HasCounts` and `Agreement` at that visit. A bound on
the retained values alone cannot replace equality to the original
tree. The selected supplier and its successful physical arrival
proof are separate inputs to this argument.

From `ret.boot`, use the existing boot front interval
(4416150000) and `boot_front` to obtain the initial scan.
Its failure log is empty by its length invariant. Its state is
the exact evaluation of `startup sk m`, which gives `Started`
and the `ExitLink` from `tailEntry sk m`.
At the evaluated boot stop, `banksAtBoot` gives the small bank
and `ret.keptBoot` identifies the retained words with those of
`tree`. Transport both through the first-scan frame with
`BankFrom.move` and `first_mem`. This yields `ScanKept` at
indices `0, 0` with the same original tree. Apply the supplier
at `owner_startup` and this `Started` witness.

The issuer also needs the exact initial-state proof. Expose the
common boot argument as `Returned.initialKeptScan`, a conjunction
of the physical link, `OwnerStartup`, `Started`, and `ScanKept`.
Both the link endpoint and the scan state are
`evalWithAnswerFn h (startup sk m)`. Project the last three
conjuncts for the existing `Returned.initialIssue` statement.
For `initialKeptOfPaid`, package that same endpoint with its link
and scan, and apply the paid supplier to the two startup witnesses.
This shares the boot proof and lets issuance consume its original
initial-state interface through the narrow stopped module.

## Fuel and stopping

Induct on the fuel of `Issues entry h m (mark p) (visit sk m)
n i j fs`, generalizing the scan state, history, and counters.
The invariant is `ScanKept entry tree h (mark p) fs i j s`.
The conclusion is `Succeeds image h s (reserve i j)`, with
the original reserve
(471(2^{25}-i)+2839000000(15-j)), using natural subtraction.

At zero fuel, the active scan makes the zero-fuel `runCap`
branch return true, contradicting `Issues`. At positive fuel,
`Issues.next` uses the same digest, salt, history and
`selectPhys` as `edgeKept`. A skip uses at most 471 steps,
preserves the retained bank, and recurses at ((i+1,j)) with
the same history. A paid failure uses the same agreement and
first-failed stage as the visit. `retryProgressKept` obtains
the concrete failure frame from `reached_end` and
`saved_stage`. It restores the protected records and the
retained bank using `KeptSteps.failure_exact`, then recurses
at ((i+1,j+1)) with the failed place and stage prepended.
The edge and paid-failure link cost at most (471+2839000000).
For actual issuance the edge and the successful paid visit
fit the same budget. The installed active bounds imply
(i<2^{25}) and (j<15), so the reserve pays these costs
before applying the induction hypothesis or completing the visit.

At the boot state assume that the cap driver does not stop.
Its false branch is the initial `Issues` instance.
`issueFuelKept` and `reserve_room` compose the returned success
with the physical boot link inside `CYCLE_LIMIT`. If
`(evalWithAnswerFn h (sub.run .sign (sk,m))).output = none`,
this contradicts `sub.run_output_eq_none_iff`. Thus the driver
has stopped, with the exact conclusion

```lean
stopped (capDriver (jobPhys (mark p) (visit sk m)) m (tailEntry sk m))
    0 0 [] h = 1
```

The same construction gives `gaveUpCap = true` through the
existing equivalence and supplies the stopped input to
`CapActualCover.ofStopped`.

## Import boundary

- `SignLogRetainedBankEdge2752` uses `KeptSteps`, the
  concrete scan, and the skip and restore guards. Those come
  from `SignLogRetainedBankSteps2752`, `SignLogCapScan2752`,
  and `SignLogCapGuard2752`. The edge proof does not consume
  `SelectedKept` or the old bank-only `edgeB`.
- `SignLogRetainedBankFuel2752` can use
  `SignLogIndexedFuel2752` for the reserve and driver
  declarations. Its proof does not consume the old
  `ProgressB` or `issueFuelB`.
- Extract the existing stage-failure frame proof from
  `SignLogRetainedBankRetry2752` with the narrow fuel and
  `SignLogIndexedRetry2752` imports. The adapter from
  `SelectedKept` to `PaidProgressKept` can stay beside the
  selected interface.
- The stopped core imports the narrow fuel, A5 startup,
  cap boot front and span, owner front, and target tail.
  Its paid supplier is an explicit argument. The existing
  `initialKept` can remain a compatibility entry point for
  consumers that keep the old selected proof.

With those simulated edges the stopped core and retry frame
have no import path to A5Stopped, A5Selected, RingReadSeek,
A5Induction, A5FirstReturn, CapWalkInit, S11Owner, or
RetainedPayment. This is a source import-graph check of the
two proposed roots. Their Lean elaboration, the independent
selected supplier, the reader comparison, and the assembled
package have separate verification obligations.
