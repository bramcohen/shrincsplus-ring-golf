# Transfer an exact stopped prefix to the evaluated run

The lower offer `Span.path` retains an exact stopped prefix.
The aggregate `FixedSegment` price alone neither transfers
this prefix nor proves absence of an earlier stop. The needed
local invariant is the following. If `observe im h stop k s`
reports exactly `k` steps, then:

- evaluating `execute im k s` is unfinished and has the state
  reported by `observe`;
- for each `r < k`, the state of `execute im r s` does not
  satisfy `stop`.

Induct on `k`, generalizing `s`. At zero both executions
return the initial state. At successor fuel, a stop at `s`,
a missing instruction, an invalid call, or a failed ordinary
step produces zero steps in `observe`. Each contradicts the
positive exact count. A valid HASH or ordinary step increases
the reported count by one, so the continuation has exact count
`k`. The standard evaluated step equality transfers the state
and exit from the induction hypothesis. For `r = 0`, use the
absence of a stop at `s`. For `r = a + 1`, rewrite by the same
evaluated step and apply the induction hypothesis at `a`.

For `Prefix im h stop s t k`, evaluating its equality with
remaining fuel zero gives `observe im h stop k s = (t,k)`.
If `stop t`, this proves that `t` is the first hit on the local
run, with an unfinished execution at the hit. A split of the
global execution at the established open start transports
the same facts to the evaluated signing trace. A phase can
then take this hit as a pass endpoint if the phase's stop
test implies the path's guard before that endpoint and holds
there. It can also use the absence fact to place an evaluated
report before an open retry endpoint.

The current oriented lower supply returns a priced
`FixedSegment` and has discarded its stopped path. The
existing lower `Span` proves the exact observation fact for
its own guard. To use it for a wider guard, prove that guard
cannot hit earlier: exact count for one guard does not imply
exact count after adding a new stop. The deterministic replay
lemma here is independent of the phase-specific guard proof.
