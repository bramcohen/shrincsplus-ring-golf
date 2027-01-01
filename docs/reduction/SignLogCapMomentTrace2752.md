# The concrete signing trace (CERT.3.2.T)

This note defines the trace that the moment leaves of CERT.3.2 speak about.
Before it, `setupTrace_of_segments` (SignLogCapMomentSetup2752) and
`replay_of_unread` (SignLogCapMomentReplay2752) took the fee, live status
and kind of the trace as free parameters. Over free parameters their
premises are false: with every fee zero, `hdom` fails. Every CERT.3.2
premise must be proved about the one trace defined here.

The definition follows SignerCensusEstimates2752, sections "Count at the
first scan (7.8.3)" and "Trace and remaining scans": cut i is the i-th
ready scan of the physical run, a live cut carries the payment count j,
one live transition is a scan with its paid continuation up to the next
ready scan, and the closing transition includes everything after the last
live cut.

## The run

Fix a submission `s`, a secret key `sk`, a finite query set `D`, and a
sample `x = (m, g)` with `m` a message and `g : D → BitVec 256`. The hash
is `h = extend D ∅ g`, the image is `s.image .sign` and the start is
`z = initialState s .sign (sk, m)`. Write

    E n = evalWithAnswerFn h (execute (s.image .sign) n z)

for the evaluated run with fuel n. `Submission.run_compressions` gives

    actual s sk x = (E CYCLE_LIMIT).compressions.

If `E n` is unfinished, its state is the machine state after n steps. By
`split_compressions_unfinished` and `split_compressions_terminal`
(EvaluatedSplitBudget), `(E n).compressions` is monotone in n. It is the
exact block count of the first n steps, or of the whole run if that ended
earlier.

## Ready scans

Time n is a *visit* when n < CYCLE_LIMIT, `E n` is unfinished and its state
has PC 0x1238, the PC of `ScanAt` (SignLogCapState2752). Only finitely
many times are visits. Let `vt i = Nat.nth visit i` be the i-th visit and
`nv = Nat.count visit CYCLE_LIMIT` their number. For i < nv,
`Nat.nth_lt_of_lt_count` gives vt i < CYCLE_LIMIT, and the visit times
strictly increase.

The payment count at visit i is `paid i = ((E (vt i)).state.getMem 0x18d8).toNat`,
the word that `ScanAt.paid` names. Cut i is *live at level j* when

    i < nv,  j = paid i,  j < 15  and  i + 2^21 j < 2^25.

The last two conditions are `LogCap.Active i j` of SignLogCapTermination2752,
restated to keep that module out of the import closure. Write `status i`
for `some j` in that case and `none` otherwise.

## Fees

Let `cut i` be the blocks through visit i when cut i is live, and the
blocks of the whole run otherwise:

    cut i = (E (vt i)).compressions   if status i ≠ none,
    cut i = (E CYCLE_LIMIT).compressions   otherwise.

The trace used in `setupTrace_of_segments` is

    fee0 x       = cut 0
    stepFee i x  = cut (i+1) - cut i
    live0 x      = status 0
    nextLive i x j = status (i+1).

Thus a live transition i → i+1 charges exactly the blocks executed from
visit i to visit i+1. A closing transition, where cut i is live and cut
i+1 is not, charges everything from visit i to the end of the run. This
covers rejection, the final output, a run that never returns to the scan
PC, and a run out of fuel.

## Partition lemma

Let `fee = segmentFee fee0 stepFee (segmentLive live0 nextLive)`. For every n:

1. if `segmentLive live0 nextLive n = some j` then `status n = some j`;
2. `fee n = cut n` when `segmentLive … n ≠ none`, and
   `fee n = (E CYCLE_LIMIT).compressions` otherwise.

*Proof.* Induction on n. At zero both sides are `status 0` and `cut 0`;
if status 0 is none, then `cut 0` is the whole run. Assume both claims
for n. If `segmentLive n = none`, then `segmentLive (n+1) = none` and
`fee (n+1) = fee n` is the whole run. Otherwise `segmentLive n = some j`,
so `status n = some j` and `fee (n+1) = cut n + (cut (n+1) - cut n)`.
Next, cut n ≤ cut (n+1). If cut n+1 is live, then vt n < vt (n+1) and
the blocks are monotone in fuel. If it is not, cut (n+1) is the whole run
and vt n < CYCLE_LIMIT. Hence `fee (n+1) = cut (n+1)`, while
`segmentLive (n+1) = status (n+1)`. This gives both claims at n+1. ∎

## Consequences

*Guard.* By claim 1, `segmentLive … i = some j` implies that cut i is live
at j. Hence `i + 2^21 j < 2^25`. This is the `hguard` premise of
`setupTrace_of_segments`.

*Dominance (7.8.3.5, CERT.3.2.8).* The condition i + 2^21 j < 2^25
fails at i = 2^25 for every j, so `status (2^25) = none` and, by claim 1,
`segmentLive … (2^25) = none`. By claim 2, `fee (2^25)` is the block count
of the whole fuel-bounded run, which is `actual s sk x`. Thus `hdom` holds
with equality for every submission, key and sample.

So `hdom` needs no termination argument and no run specification: the
closing transition absorbs every block after the last live cut. The cost
of that choice moves to the laws that bound one transition. Those are
StageLaws and Replay (CERT.3.2.3–3.2.7) and the setup bound
(CERT.3.2.2). They must bound the closing transition as well, using the
scan and paid-cut specification of 7.7 (`LogCap.Local`, `Loop.scan`,
`Loop.paid`, `Loop.reject`). In particular the correspondence between
cut i here and `Ready i j` of SignLogCapLocalWitness2752 (one visit to PC
0x1238 per ready scan, with no extra visit inside a scan or paid segment)
is an obligation of those leaves, not of this one.

## Lean

`SignLogCapMomentTrace2752` defines `visit`, `nv`, `vt`, `paid`,
`status`, `cut`, `fee0`, `stepFee`, `live0` and `nextLive` as above. It
proves the partition lemma (`segment_status`, `segment_fee`), the guard
(`trace_guard`) and dominance with equality (`trace_fee_terminal`,
`dominates_7_8_3_5`). Its only new import outside the moment modules is
EvaluatedSplitBudget.
