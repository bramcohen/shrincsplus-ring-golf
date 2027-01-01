# CERT.3.2.6.0 fresh quote adapter audit

Source verdict **SOUND as a conditional adapter** for
`Alias29.U2752.LogCap.Price.hfresh_w_concrete` in
`SignLogCapMomentFreshConcrete2752` at
`6f82967f2b61ae932c69c0afd80933f2f7629f93`. The adapter also has a
keyed-transcript version at `b3a4551ff4f645728c7d498c24fd7bba2b659f4f`.
The installed instantiation remains open. This is a source inspection.
No Lean build or axiom output is claimed.

## Statement and proof

Fix the submission and key, the witness tree and mark functions, a
message, cut, level, transcript cell, scan coordinate in D, base bill
b₀, class mark and failure history, and width. The mean of the next-cut
quote on the live fresh event in that cell is bounded by the physical
selector mass in the same cell times
`blockRate BUDGET_SIGN ^ b₀ * rate15 * (freshSlope j * zWidth w + freshOffset j)`.
Both means include their event indicators inside the expectation, so zero
cell mass requires no division. The quantified inputs include monotone
stage times, the four success flags, prefix coverage, a class
identification and scan charge, stopping facts, and four stage price laws.

The adapter specializes `hfresh_w_of_stages` at `msgTrace` with
`sheetInner sheet15Flow`. On the live fresh event, `hclass` fixes the
scan query, mark and failure history. Evaluating `extend` at the
in-domain coordinate gives the reply, and `kindAt_fresh_iff` identifies
the actual selector output with the class selector at that reply.
The remaining pointwise conditions come from `hstop` and the bill bound.

For the bill bound, write A, B, C, E, F for the run blocks at the scan
and the four stage ends, and P for the fee at the next cut. Monotonicity
makes the four natural-number stage differences sum to F − A. The
terminal difference is P − F with truncation at zero. Hence
P ≤ F + (P − F), including when P < F. Combining with A ≤ b₀ + 1 gives
the required upper bound. No comparison of the owner end time with the
next cut is needed for this inequality.

For cost constancy, equality of a stage transcript gives equality of its
recorded boundary times and each revealed table at those times. For the
calls made by the first run, coverage puts the coordinates in D. Equality
of the table entries then gives equal replies, using injectivity of
`some`. The second run evaluates identically by `Asked.eval_on_calls`
with the first run as reference. Taking compression counts at each
boundary gives the required equality of the differences. The fold in
`hfresh_w_of_stages` partitions by each boundary fiber and factors out
the common nonnegative earlier cost. The reach and success tests stay
inside the weighted means. The four stage laws can then be applied in
reverse order.

## Checklist edges

Recorded premise IDs are `CERT.3.2.1`, `CERT.3.2.K`, `CERT.3.2.CH`,
`CERT.3.2.6.S`, `CERT.3.2.6.1`, `CERT.3.2.6.2`,
`CERT.3.2.6.3`, and `CERT.3.2.6.4`.

- Stages 0 through 3 at `4c3706104e333653db61cee4717c76b72638bbec`
  match the corresponding price law conclusions at the recorded
  adapter SHA when the parameters agree. The stage reductions still
  require their own coupling and exception hypotheses. Stage 3 also
  needs the event inclusion supplied by the selector part of `hclass`.
- The stopping producer at `829402f9927b6baf62f347a7fef0a6c95088acda`
  is `SignLogCapMomentStageBounds2752.hstop_of_collapsed_times`.
  Its outputs match the five branches of `hstop`. Its inputs include
  physical time collapses, next-cut fee bounds and successor status.
  The checklist row currently points to `SignLogCapMomentCoupling2752.hstop`.
- The prefix and chain commits `1e4f73575811f5c7243be411c16aab69f4f59fdb`
  and `2cb5cf89f8615ec74d139d9cb3a784f9a4938032` give ingredients for
  class data and stage boundaries. The chain theorem in the latter
  module is named `chain_fiber`. The adapter calls its own generic
  `hfresh_w_of_stages`, and no application in this proof identifies
  `StageTimes` and `succ3` through `succ0` with an installed run or
  supplies the scan-block bound. The full `hclass` remains open.
- The recorded adapter and stage reduction SHAs use the sign-only
  transcript. The chain commit adds `top` and reveals keygen reads in
  that transcript. At `b3a4551ff4f645728c7d498c24fd7bba2b659f4f`
  both the adapter and stage reductions already use the new signature.
  The adapter proof is unchanged apart from the transcript parameter.
  Record the matched revisions for keyed integration.
- The adapter still explicitly quantifies `hcov` on both revisions.
  No listed edge was found supplying this premise. For the three
  constancy lemmas it can instead be removed by splitting on membership
  in D: off D both sample hashes have the same default reply, as in
  `TraceData.hashOf_out` at the keyed revision. This concerns prefix
  replay only, and does not establish coverage for any other consumer.

Census 7.8.5.5.1–4 and 7.8.7. Source audit only. Certified value and
Lean source deltas are zero. Build-time delta unmeasured.
