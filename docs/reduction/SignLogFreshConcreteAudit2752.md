# CERT.3.2.6.0 fresh cost bridge audit

**Verdict SOUND for the stated conditional bridge.** Source
inspection at checklist revision `6f82967f2b` and at the keyed
revision `b3a4551ff4` verifies the application of
`hfresh_w_of_stages` in `SignLogCapMomentFreshConcrete2752`.
It leaves the physical hypotheses of `hfresh_w_concrete` open.

## Bridge application

`msgTrace` projects the actual fee, live and kind at each cut.
`kindAt_fresh_iff` identifies the simultaneous fresh-kind and
width tests with `physKind = .fresh w`. On an active class,
`hclass` supplies the address `q₀`, mark, failure history and
the scan bound `b₀ + 1`. Because `q₀ : D`, the actual
`scanReply` at that address is exactly `g q₀` under `hashOf`.
Thus the concrete class implies the selector test used to measure
the right-hand side.

Along the supplied `StageTimes`, `runBlocks_mono` makes the
four stage differences telescope to the owner-end blocks less
the scan blocks. Adding the truncated difference from the
owner-end blocks to the next fee bounds the next fee in both
orders of these quantities. This proves the fee inequality with
the stated scan bound. It uses the input's scan bound on each
sample in the class.

Equal intermediate transcripts give equal boundary times and
equal recorded replies through the included boundaries.
`hcov` puts every actual signer read by such a time in the
domain of its partial table. Each of those coordinates therefore
has a recorded reply on the first sample, and equality gives that
same reply on the second sample. `Asked.eval_on_calls` compares
the two evaluations from the common initial state, so the
compression counts at those boundaries agree. At HT0 this fixes
the three preceding costs, at HT1 it fixes two, and at HT2 it
fixes one. This gives the exact three constancy arguments.
The four supplied stage inequalities enter in the order
Owner, HT0, HT1, HT2, with the same class tests and cost differences.
The keyed revision replaces the initial class transcript throughout
by the version observing `top`'s key-read view.

## Open physical premises and checklist scope

- `hcov` is an explicit coverage premise for all signer reads
  ahead of the stated cycle limit. The keyed revision's
  `readBefore_subset_of_le` gives monotonicity of the read lists.
  Coverage of the full run, specialized to the same installed
  domain, would then give `hcov`. The bridge itself does not
  supply that coverage.
- `hclass` needs the scan address, mark, failure history and fee
  on the same active class. The keyed-view construction helps
  fix the observations. The bound on scan blocks must still be
  supplied on that class.
- At `829402f992`, the stop supplier is
  `SignLogCapMomentStageBounds2752.hstop_of_collapsed_times`.
  The proof converts concrete branch conditions into the exact
  five conjuncts required by `hfresh_w_concrete`. Its assumptions
  include the later cut equalities on failures, terminal fee
  at most the owner-end blocks on failures, the next level or
  termination on failures, and terminal fee at most owner-end
  blocks plus 154 with termination on success. Thus this revision
  contains a reduction with no numerical estimate left at that
  step. The installed cut, fee and live facts are still required.
  Monotone cuts alone cannot imply failure collapse. For example,
  a monotone two-boundary block trace with HT2-end blocks zero and
  HT1-end blocks one is compatible with the order even if its
  first success flag is false. The required zero HT1 cost fails
  on this abstract trace.
- The stage coupling hypotheses remain the scope of
  CERT.3.2.6.1–4. The stopping-cut and unused-slot findings in
  [StagePrefixWitness2752.md](StagePrefixWitness2752.md) concern
  their concrete supply. They leave this implication intact.

No Lean run or axiom validation is recorded by this audit.
