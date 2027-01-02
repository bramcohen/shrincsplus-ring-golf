# The scan read at the beginning of a fresh stage (RL-02)

Take the installed signer sub and a live cut i at level j. Write
x = (m,g), h = hashOf x, and n = cutTime sub sk ready i x.
Cuts.segment_status and Cuts.cut_ready give an unfinished run at n
and a ScanAt witness at its state. LogCap.call from
SignLogCapScan2752 gives 12 ordinary steps followed by one valid
hash at SaltWire.index (entryOf sub sk x) h i. This is exactly
scanQuery sub sk i x.

The required call-list transfer is the following continuation
lemma. Let r = evalWithAnswerFn h (execute im n s). If r is
unfinished, every query in the calls of execute im k r.state
belongs to the calls of execute im (n+k) s. Prove it by induction
on n. At zero the states coincide. A valid hash contributes its
query at the head of the larger call list and the induction
hypothesis applies to its evaluated continuation. An ordinary
instruction adds no query and leaves the same induction step.
An exhausted fetch, invalid instruction, rejected call or halt
contradicts the unfinished premise. State and exit are unchanged
by the evaluator's charge records.

At n, use the 12-step Call.prep.execute equality on fuel one.
The outer charge is a map and contributes no calls. The valid
hash equality exposes scanQuery as the first call at that
endpoint. Apply the continuation lemma with k = 13. Thus
scanQuery belongs to readBefore sub sk m (n+13) g.

Call.execute at fuel zero gives an unfinished run after that
suffix, with exactly one additional block. The evaluated split
of the unfinished prefix at n transfers this to the whole run.
The definition of feeAt and Cuts.segment_fee identify its live
value at i with runBlocks at n. Consequently the concrete
scan-fuel choice gives

    runBlocks sub sk x (n + 13) = feeAt sub sk tree mark i x + 1.

The chosen tScan also needs n + 13 ≤ CYCLE_LIMIT. Merely knowing
n < CYCLE_LIMIT does not imply this bound. If the actual run at
CYCLE_LIMIT has a terminal exit, then n + 13 is strictly smaller:
otherwise terminal stability at extra fuel would contradict the
unfinished run just proved at n + 13. A bounded live-cut theorem
is another sufficient input. The call-list and block identities
do not depend on either fuel bound. They supply the scan-read
and scan-fee facts once the bounded tScan is chosen.

When a prefix replay identifies the live cut on two tables
through n + 13, its 13-step offset identifies tScan as well.
This handles the scan boundary independently of the later
stage success tests.
