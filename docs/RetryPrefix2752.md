# Exhaustion of the honest signing loop

[RetryPrefix2752.lean](../src/RetryPrefix2752.lean) proves the induction
for [RetryH.H](../src/Uniform2752RetryH.lean). With `n` attempts and
`k` rejection slots remaining, `Access.limitBy` gives

```
E[W · exhausted] ≤ E[W] · H s r n k.
```

The two zero-counter cases have price one. A skip consumes one attempt, a
retry consumes one attempt and one slot, and issuing has price zero. The
same prefix weight must give skip mass at most `s · E[W]` and retry mass
at most `r · E[W]`. The two rates and the weight are nonnegative.

## Why the prefix matters

An environment specifies the whole outside table and salt tape. A prefix
may depend on answers already read. The relation `free` specifies what
can still be refreshed. On the support of `W`, the history must be ready
and `W` must be invariant under every allowed refresh.

`parts` splits the expectation by the observed decision **including its
successor history**. Only the finite image of the decision is needed.
`Moves` requires each continuing decision to transfer readiness. It
also requires later refreshes to preserve the old observations and
the decision. Thus `descend` can restrict `W` to the corresponding
decision and use the resulting weight for the next induction step.
No division by the mass of a prefix is needed.

`Access.resample` gives a way to prove `Rates`. Supply a refresh that
preserves the uniform mean and is allowed at ready histories. Prove both
one-step caps averaged over its fresh draws at each such history.
For either indicator `G`, the proof applies mean preservation to
`W · (1 - G)`. Invariance on the support suffices because `W` can only
increase under a refresh from a zero-weight point.

## From a loop to an event

[RetryPrefixLoop2752.lean](../src/RetryPrefixLoop2752.lean) uses an
environment `(D → BitVec 256) × (Fin fuel → BitVec 256)` for a finite
query set `D`. It hides the message answers, then restores the separate
tape at the consecutive salt queries selected by the seed. For
`fuel ≤ 2^64` the positions are distinct. Restoring the original draws
preserves every answer covered by `Seen` through that window.
Under `LocalStep`, `replay` thus preserves exhaustion of the actual
`Uniform2752.Loop.loop` with its seed and empty history.

[RetryPrefixEvent2752.lean](../src/RetryPrefixEvent2752.lean) uses
`SaltWire.tape_expect` to average the two components together. For
a program `p`, `D` must cover both its footprint and the message pool.
Given an implication from the event on each execution to eligibility
and loop exhaustion, `event_le` bounds the event probability by
`E[eligible] · H s r fuel slots`. Eligibility depends on the hidden
table. Its indicator must itself be a legal initial prefix.

`gives_up_tail` specializes to the seeded loop with every initial
environment ready. At 2²⁵ attempts and 26 slots, `s ≤ 1 - 1/120000`
and `r ≤ 1/10^10` give a probability at most 2⁻³⁹⁵ by `RetryH.tail`.
The proof still needs the job's locality, readiness, transition and
averaged rate facts. Instantiating these for the candidate and relating
the actual signing image to this event remain separate obligations.
