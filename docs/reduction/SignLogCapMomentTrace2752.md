# The concrete signing trace (CERT.3.2.T)

This note defines the trace that the moment leaves of CERT.3.2 speak about.
Before it, `setupTrace_of_segments` (SignLogCapMomentSetup2752) and
`replay_of_unread` (SignLogCapMomentReplay2752) took the fee, live status
and kind of the trace as free parameters. Over free parameters their
premises are false: with every fee zero, `hdom` fails. Every CERT.3.2
premise must be proved about the one trace defined here.

The definition follows SignerCensusEstimates2752, sections "Count at the
first scan (7.8.3)" and "Trace and remaining scans". Cut i is the i-th
ready scan of the physical run, and a live cut carries the payment count
j. One live transition is a scan with its paid continuation up to the
next ready scan. The closing transition includes everything after the
last live cut.

## The run

Fix a submission `s`, a secret key `sk`, a finite query set `D`, and a
sample `x = (m, g)` with `m` a message and `g : D → BitVec 256`. The hash
is `h = extend D ∅ g`, the image is `s.image .sign` and the start is
`z = initialState s .sign (sk, m)`. Write

    E n = evalWithAnswerFn h (execute (s.image .sign) n z)

for the evaluated run with fuel n. `Submission.run_compressions` gives

    actual s sk x = (E CYCLE_LIMIT).compressions.

If `E n` is unfinished (`runOpen n`), its state `runState n` is the
machine state after n steps. By `split_compressions_unfinished` and
`split_compressions_terminal` (EvaluatedSplitBudget), the block count
`runBlocks n = (E n).compressions` is monotone in n. It is the exact
block count of the first n steps, or of the whole run if that ended
earlier.

## Ready scans

The trace is read along a predicate `ready x i j` on machine states. In
use it is `LogCap.Ready z tree h mark i j` of SignLogCapState2752, that
is ∃ fs, `ScanAt z tree h mark fs i j`, with `tree` and `mark` from the
7.7 witness (`Witness` in SignLogCapLocalWitness2752). The trace and the
dominance below hold for every predicate, so the trace module imports
neither the witness nor the physical proofs.

Cuts are times of the run, found by first hitting:

* cut 0 is the least n < CYCLE_LIMIT with `runOpen n` and
  `ready 0 0 (runState n)`, at payment count 0;
* if cut i is at time n with count j, cut i+1 is the least m with
  n < m < CYCLE_LIMIT, `runOpen m`, and `ready (i+1) j` or
  `ready (i+1) (j+1)` at `runState m`. Its count is j if `ready (i+1) j`
  holds there and j+1 otherwise;
* if no such time exists, the cut and all later cuts are absent.

This is `Cuts.cutAt`. Cut i is *live at level j* when it exists with count
j, j < 15 and i + 2^21 j < 2^25. The last two conditions are
`LogCap.Active i j` of SignLogCapTermination2752. They are restated so that
module stays out of the import closure. Write `status i` for `some j` in
that case and `none` otherwise.

By construction a live cut is a ready state of the unfinished run
(`cut_ready`): at time `cutTime i < CYCLE_LIMIT` the run is unfinished and
`ready i j` holds. The cut times strictly increase (`cutAt_succ`). First
hitting matters for the later leaves. A `FixedSegment` path from a ready
state to the next cut reaches some state with the next predicate, or
stops. The least such time is no later, so its block count is no
larger.

## Fees

Let `cut i` be the blocks through cut i when it is live, and the blocks
of the whole run otherwise:

    cut i = runBlocks (cutTime i)   if status i ≠ none,
    cut i = runBlocks CYCLE_LIMIT    otherwise.

The trace used in `setupTrace_of_segments` is

    fee0 x         = cut 0
    stepFee i x    = cut (i+1) - cut i
    live0 x        = status 0
    nextLive i x j = status (i+1).

Thus a live transition i → i+1 charges exactly the blocks executed from
cut i to cut i+1. A closing transition, where cut i is live and cut i+1
is not, charges everything from cut i to the end of the run. That
includes rejection, the final output, a run that never reaches another
ready state, and a run out of fuel.

## Partition lemma

Let `fee = segmentFee fee0 stepFee (segmentLive live0 nextLive)`. For every n:

1. if `segmentLive live0 nextLive n = some j` then `status n = some j`;
2. `fee n = cut n` when `segmentLive … n ≠ none`, and
   `fee n = runBlocks CYCLE_LIMIT` otherwise.

*Proof.* Induction on n. At zero both sides are `status 0` and `cut 0`;
if status 0 is none, then `cut 0` is the whole run. Assume both claims
for n. If `segmentLive n = none`, then `segmentLive (n+1) = none` and
`fee (n+1) = fee n` is the whole run. Otherwise `segmentLive n = some j`,
so `status n = some j` and `fee (n+1) = cut n + (cut (n+1) - cut n)`.
Next, cut n ≤ cut (n+1). If cut n+1 is live, its time is later than cut n
and the blocks are monotone in fuel. If it is not, cut (n+1) is the whole
run and cutTime n < CYCLE_LIMIT. Hence `fee (n+1) = cut (n+1)`, while
`segmentLive (n+1) = status (n+1)`. This gives both claims at n+1. ∎

## Consequences

*Guard.* By claim 1, `segmentLive … i = some j` implies that cut i is live
at j. Hence `i + 2^21 j < 2^25`. This is the `hguard` premise of
`setupTrace_of_segments`.

*Ready cuts.* By claim 1 and `cut_ready`, every live segment state is a
ready state of the run at its cut time (`trace_cut_ready`). With
`ready = LogCap.Ready z tree h mark` this supplies `ScanAt` at every live
cut. That is where the live-cut correspondence of SignerReplayPrice2752
starts.

*Dominance (7.8.3.5, CERT.3.2.8).* The condition i + 2^21 j < 2^25
fails at i = 2^25 for every j, so `status (2^25) = none` and, by claim 1,
`segmentLive … (2^25) = none`. By claim 2, `fee (2^25)` is the block count
of the whole fuel-bounded run, which is `actual s sk x`. Thus `hdom` holds
with equality for every submission, key, sample and ready predicate.

So `hdom` needs no termination argument: the closing transition absorbs
every block after the last live cut. The cost of that choice moves to
the laws that bound one transition. Those are the setup bound (CERT.3.2.2)
and StageLaws and Replay (CERT.3.2.3–3.2.7). They must bound the closing
transition as well, using the scan and paid-cut specification of 7.7
(`LogCap.Loop.scan`, `Loop.paid`, `Loop.reject`) together with first
hitting above.

## Trace data

The leaves of CERT.3.2 need more than fee and live status. They prove
against the following single definitions (SignLogCapMomentTraceData2752).
`tree x` and `mark x` are the witness data of the 7.7 `Witness` at the
hash `h = extend D ∅ x.2`, taken as functions of the sample.

* `readyOf x = LogCap.Ready z tree h mark`, the ready predicate of the cuts.
* `liveAt i`, `feeAt i`, `cutState i`: live status, cumulative fee and
  machine state at cut i.
* `fsAt i`: at a live cut, a failure history `fs` with
  `ScanAt z tree h mark fs i j` at the cut state (`fsAt_scanAt`); empty
  otherwise.
* `scanQuery i = SaltWire.index z h i`, the scan coordinate, and
  `scanReply i = h (scanQuery i)`.
* `physKind i = PhysSelect.kind mark (fsAt i) (scanReply i)`. Its class is
  `kindAt i` (skip, shared or fresh) and its shared stratum `stratAt i`.
* `readAt i`: the queries issued in the first `cutTime i` steps
  (`Asked.calls`). `keyRead top`: the queries of the keygen tree
  computation `top` (in use `d.tree sk`). `transcript top i : D → Option
  (BitVec 256)` reveals the reply at each coordinate of D read by either.
  It is a finite type, as `replay_of_unread` needs.
* `keyView top`: the revealed keygen answers. `keyedView f top x =
  f x.1 (keyView top x)`. `keyView_const`: two samples with the same
  transcript have the same keygen view. The proof: they agree on every
  keygen call in D, and answer 0 off D, so `calls_on_calls` gives the same
  call list, hence the same view. `keyedView_onClass`: a keyed-view
  function read by `onClass` on a transcript class is its value at the
  sample.
* `sampleTrace inner` on `Sample D` and `msgTrace m inner` on
  `D → BitVec 256` package fee, live and kind with any `inner`.
  `sampleTrace_setup` shows the first is the segment trace of
  `setupTrace_of_segments`.
* `onClass τ f dflt c` reads f on a point of class c. `onClass_eq` says
  it is f y on the class of y when f is constant there. This supplies the
  class-indexed `q₀ b₀ mark fs` of `replay_of_unread`.

The facts that make these definitions useful are the leaves'
obligations. They include constancy of live status, fee, mark and fs on
transcript classes, the unread scan coordinate, and the charges of each
transition.

## Segment transfer

The 7.7 evidence gives `FixedSegment image h P s b o`: a bound on paths
from s to a state with P, or to an exit. The one-step leaves need its
consequence for the evaluated run. By induction on the segment
(SignLogCapMomentReach2752, `FixedSegment.reach`), for some fuel k the run
from s uses at most b blocks and is either unfinished in a state with P,
or has exited. A closed path is bounded at every fuel by
`FixedSegment.sound`. With fuel o + 430 b + 1, the cycle count shows the
run has exited, as in `FixedSegment.closed_iff`. Ordinary steps move fuel
by the step count at zero blocks (`Steps.execute`). A hash step adds its
query blocks (`execute_hash`).

`reach_after` places this inside a longer run. If the run from z is
unfinished at time n in state s, then by `evaluated_execute_split` some
time n + k adds at most b blocks and is a state with P or an exit. With
first hitting, the least such time is no later. So the blocks from a cut
to the next cut, or to the stage entry that ends a shared prefix, are at
most the segment's b.

## Shared prefix (CERT.3.2.7, hshared_kind)

`hshared_kind` asks, at a live cut i with level j of a shared scan at
stratum s:

  fee(i+1) ≤ b₀ + 1 + prefCost + tailCost  and  prefCost ≤ sharedPrefixBlocks s.

If prefCost and tailCost were free, the pair could be met by prefCost = 0
and tailCost = fee(i+1) - b₀ - 1. All content would then sit in
`htail_fiber`, which would have to pay the hard prefix with no D_pref
factor. So both are pinned to the run (SignLogCapMomentPrefix2752).

**Stage ends.** Take `R = Ready z tree h mark` and the paid chain of the 7.7
witness (`Pay.rows_with_decode`). For a layer l, `StageEnd i j l v` says
that for some fs, old, d and p we have `ScanAt z tree h mark fs i j old`,
`selectPhys mark fs (h (index z h i)) = some p`,
`Following extra old d p (2^25-(i+1)) (26-(j+1)) l v` and `Tables v`. This
is the entry of the row after l: the Request of ht1 after ht2, of ht0
after ht1, and the Ring after ht0. Stratum s has layer `layerOf s`, with
0 ↦ ht0, 1 ↦ ht1 and 2 ↦ ht2. So its fresh tail starts at
`StageEnd (layerOf s)`. The stops of stratum s are

  Stop s v := StageEnd i j (layerOf s) v ∨ Cut R (i+1) j v ∨ Cut R (i+1) (j+1) v.

**Prefix end.** `prefTime s i` is the first time m ≥ cutTime i at which
the run is either unfinished in a Stop s state or has exited. It is
cutTime i when no such m exists, or when cut i is not live.
`prefBlocks = runBlocks (prefTime)` and

  prefCost s i = prefBlocks - fee i - 1,   tailCost s i = fee(i+1) - prefBlocks

(truncated). The fee inequality is then pure arithmetic:
fee(i+1) ≤ tailCost + prefBlocks and prefBlocks ≤ fee i + 1 + prefCost.
With `hlive` (fee i = b₀ on the class) it is the first half of
`hshared_kind`.

**Prefix bound.** At a live cut, fee i = runBlocks (cutTime i) (the
partition lemma), and the state there is `Ready z tree h mark i j`. The
fixed-hash segment from that state to Stop s has at most
1 + sharedPrefixBlocks s blocks:

* scan (`LogCap.scan installed.back`): 1 block, to `Cut R (i+1) j`, a
  stop, or to `Pay i j`;
* from `Pay`, launch and decode (`launch_with_decode`: ordinary steps,
  0 blocks), then the ht2 row (`row_with_decode`, (rowCost ht2).1 =
  2100738 ≤ hardBlocksHT 2), to `StageEnd ht2` or `Cut R (i+1) (j+1)`;
* from `StageEnd ht2 = Request ht1`: the ht1 row, 2210764 ≤ hardBlocksHT 1,
  to `StageEnd ht1` or a cut;
* from `StageEnd ht1 = Request ht0`: the ht0 row, 1866859 ≤ hardBlocksHT 0,
  to `StageEnd ht0` or a cut.

Stratum s stops after the row of layer s. Its bound is the sum over the
layers from ht2 down to layerOf s, which is sharedPrefixBlocks s. By
`FixedSegment.reach_after` some m ≥ cutTime i with a stop or exit has
runBlocks m ≤ fee i + 1 + sharedPrefixBlocks s. The first such time is no
later, and runBlocks is monotone, so prefBlocks ≤ fee i + 1 +
sharedPrefixBlocks s. That gives prefCost ≤ sharedPrefixBlocks s. The
bound holds for every scan, shared or not. The kind matters only for the
first conjunct of `hshared_kind`: the selector kind at the class data is
`.shared s w`. That conjunct follows from `physKind i = .shared k w`,
where k < 3 because `stratum` takes values 0, 1 and 2, once the class
data agree with the sample (mark, fsAt, scanQuery: the class-constancy
facts).

**Keyed witness data (CERT.3.2.K).** The keygen tree reads coordinates of
D, so a function of the message alone cannot be the witness data. `tree`
and `mark` are taken as `keyedView tree0 top` and `keyedView mark0 top`:
functions of the message and the revealed keygen answers. The transcript
reveals those answers, so both are constant on every transcript class. The
class mark `onClass … (keyedView mark0 top)` then agrees with the sample
by construction (`hmark_keyed`). Whether the 7.7 witness holds with
keyed-view data at every table is CERT.3.2.K2, which is not proved here.

Inputs taken as given: the 7.7 witness data `parts : ∀ i j l,
CountedSupply z tree h mark i j l` for each sample. The owner row is not
needed: it lies in the tail.

## Lean

`SignLogCapMomentTrace2752` §1 (`Cuts`) defines `cutAt`, `time`,
`status` and `cut` over an abstract run. It proves `cutAt_spec`,
`cutAt_succ`, `cut_ready`, `cut_mono`, the partition lemma
(`segment_status`, `segment_fee`), `terminal_fee` and `guard`. §2
instantiates them on the sign run: `fee0`, `stepFee`, `live0`,
`nextLive`, `cutTime`, with `trace_fee_terminal`, `dominates_7_8_3_5`,
`trace_guard` and `trace_cut_ready`. Its only new import outside the
moment modules is EvaluatedSplitBudget.
