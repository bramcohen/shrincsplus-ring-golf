# Charge a physical tape at the scheduler's first stop

A paid stage price uses the difference of global compression counters.
A physical `TimedCalls` tape gives the exact execution from the request
state, at some native length `k`. Its query list is ordered and retains
repetitions. Charge each query by `Query.blocks` before any splitting into
fresh and replayed answers for probabilistic coupling.

Fix a sample `x` and open global time `a`. Let the actual tape from
`runState sub sk x a` end in `t` with query list `qs`. Take its native
length `k`. Specializing the tape's suffix equality to fuel zero gives
`calls (hashOf x) (execute image k (runState sub sk x a)) = qs`.
Use `Riscv.execute_compressions` and `compBlocks_eq_listBlocks` to turn
this into an equality for the local execution counter. The open global
split at `a` then adds the prior compression total. This gives
`runBlocks sub sk x (a+k) = runBlocks sub sk x a + listBlocks qs`,
alongside the open endpoint and its exact state.

The raw list length is a valid substitute only under an explicit
one-block premise on its queries. For example a single query with
`q.blocks = 2` has a singleton raw log while its compression counter
increases by two. Omitting a repeated request from the coupling's fresh
projection does not remove its charge from the physical log.

Let `run` be the scheduled execution with its constant context,
`stop` its stage predicate, and `a = e n g`. To bound the observed
stage charge, it suffices to prove that the physical endpoint at
`a+k` is a candidate for `stop n`. By the first-stop theorem
`e (n+1) g ≤ a+k`, since a candidate strictly before this first stop
is impossible. By monotonic global compression counters,
`runBlocks sub sk x (e (n+1) g) - runBlocks sub sk x a ≤ listBlocks qs`.
This works even if the scheduler stops earlier than the full tape.
If the tape endpoint is the actual first stop, the inequality is an
equality. The only premises of this comparison are the open start and
a witness that the same tape ends at a scheduled candidate.
