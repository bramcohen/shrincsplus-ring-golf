# The shared-tail output from a typed Owner return

The existing `SignerLog.Scan.TargetStages.Retry.A5.packed` theorem
gives a stopped prefix from an `Issue.Opening.Typed` return to an
issued halt. Its `TracePrefix` has the empty query list. The
ordinary-cycle allowance 84,845 in that theorem is a step count.
The empty trace, not the step count, controls the output blocks.

## Recover an ordinary path from the empty stopped trace

For any image, hash, stop predicate, start state and fuel, if the
actual query list of `selfRunUntil` is empty, then some
`Steps` path reaches its evaluated endpoint. The path need not
use all the fuel. Prove this by induction on the fuel. The cases
where the stopped interpreter returns the current state take
`Steps.refl`. In the valid HASH case the actual query is the
head of the call list, contradicting emptiness. In the ordinary
step case the evaluation map preserves calls, so the shorter
stopped trace is empty and its path can be prepended by the
fetched ordinary step. This argument tracks the same answer path
and requires no assumption about query inputs or distinct calls.

Apply the lemma at the exit time from `A5.packed`.
`Prefix` at continuation fuel zero identifies the state with the
issued endpoint, and `TracePrefix` at zero proves the calls are
empty. At the endpoint, `issued = true` gives the HALT fetch and
mode. Append the zero-block terminal segment to the ordinary path.
The resulting closed fixed-hash segment charges zero blocks, even
if the available cycle fuel ends partway through it
(`FixedSegment.sound`).

## Transfer to the priced cut

Let the actual signer state at time `t` be a typed Owner return
and still open. Splitting the actual execution at `t` and applying
the closed segment shows that `runBlocks m = runBlocks t` at
every `m ≥ t`.

Suppose cut `i,j` is live and there are no eligible Ready states
for cut `i+1` before `t` and after the current cut. If there
were a live successor, its cut time `m` would be at least `t`.
Since it is both open and Ready, `ready_clock` charges one
additional block by `m+13`. This contradicts block stability from
`t`. The next status is therefore `none` and the next fee is
the full-run fee, equal to the blocks at `t` if
`t ≤ CYCLE_LIMIT`.

For `TailEstimates.hend`, take the final `Next` predicate to
require `Issue.Opening.Typed`. On a path that passed every stage,
`PassC` makes the final time open and before `CYCLE_LIMIT`.
`quietC` gives the before-endpoint Ready exclusion. The exponent
in `hend` is zero and the continuation quote is one. The desired
bound follows from `1 ≤ priceQ 154`, using
`blockRate_pow_le_priceQ` and `1 ≤ blockRate BUDGET_SIGN`.
The machine supply for the final pass predicate and its
conditional weighted price remains to be established.
