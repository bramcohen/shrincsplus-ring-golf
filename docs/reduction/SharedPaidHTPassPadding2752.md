# Excluding Ready through a successful physical HT handoff

A Ready candidate at time `r` issues its scan query at time `r + 13`. If the
local paid prefix from `a` through `u` contains no message requests and
`a ≤ r` and `r + 13 ≤ u`, this is impossible. The proof uses only the
long-prefix branch of `no_ready_on_paid_interval`. Split the global run at
`a`, transfer the candidate's scan to the local run, and extend the call
list up to `u - a`. Neither rejection nor an exit at `u` is needed.

Suppose the actual HT body reports success and let `v` be the following
state reached by its timed handoff. The body and handoff have a scan-free
request list. To rule out Ready through the handoff itself, extend it by
at least thirteen scan-free instructions from `v`.

* For HT0 the following state is a `Ring` at PC `0x69cc`.
  `RingMeta.to_ordinary` runs at least 901 ordinary instructions from this
  PC, with an empty request list. Append that timed prefix.
* For HT1 the following state is an HT0 request. Its actual builder prefix
  is scan-free by the builder permission theorem. Its request list has
  `LowerLeaf.All.blocks .ht0` entries, which exceeds thirteen. A raw
  execution of fuel `n` issues at most `n` requests, by induction over the
  interpreter: a valid hash contributes one, an ordinary instruction
  contributes zero, and terminal branches contribute zero. The exact
  timed builder prefix therefore has at least thirteen instructions.

The concatenated prefix rules out a Ready at any time from the body start
through the physical handoff. For the canonical shared stage with that
actual request at its start, the first stop is no later than this handoff.
At the handoff the expected next phase holds, or the fuel boundary already
makes it a stop. Thus a reached HT first-stop candidate on a physical
success path cannot be the unchanged Ready state. The final-level miss
case uses the separately proved prefix to rejection. This argument only
needs the short following prefix, including when the next paid stage is
Owner.
