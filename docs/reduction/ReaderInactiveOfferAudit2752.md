# R.9.3.C and R.5.4.3.3.7 inactive offer audit

**Verdict SOUND by source inspection at `d288a6bc05`.**
The audited declarations are `paidInactiveSuccess` in
`Uniform2752NoncePaidInactive` and
`deterministic_normalized_observation` in
`Uniform2752NonceNormalizedStart`.

## Deterministic normalized observation

The input to `NormalizedOffer` is the actual returned paid
offer and a normalized seek state at its place with its exact
HT0 carry. The high portion of that state is relative to the
fixed signing input. The conclusion is existence of an ordered
observation for the physical zero vector and original hash,
starting at that state and carrying the supplied upper fact.

`snapshotOfReturned` gives the realized snapshot and the
paid witness. The exact-return equality aligns its endpoint
with the return in the live tracking proof. A return view
supplies the snapshot's flags, links and half roots.
`ReturnedOffer.trackedReturn` then runs the normalized
tracking comparison under `Ordered.focused`. Its vector
agreement comes from `focusedVector`, in the orientation
physical to canonical. Its public reads agree by
`focusedSame` on the public component. The exit uniqueness
comparison uses the actual returned offer's typed completion.
The back-only alternative would have the other return indicator
at the same endpoint, so it contradicts that completion.
The surviving tracked return supplies the paired hit and the
normal endpoint. `mixedControl` transports coverage and
the presence flags to that endpoint. Finally `GoodAt.observed`
uses the first-exit witness, those flags, coverage and the upper
fact to produce the required ordered observation.

## Installation on the paid rows

`PaidInactiveSuccess` ranges over usable installed triples
and requests an ordered observation when the menu is inactive
at the offered place. Its table, trial and member come from
the same paid ordered rows and `back`. In
`paidInactiveSuccessOfObservation`, the argument
`offered_to_eligiblePaid` is instantiated at `paidOrderedData`.
It uses the matched installed gate, its kept reads and the
installed coefficient to give a returned offer with the
trial's secret key, hash and place. Eligibility records the
true leaf, scheduled top and relevant direct reads. This
construction uses the actual offer and also works when the
activity assumption is available.

From eligibility, `offerCarry_eq` identifies the installed
carry with that exact paid offer's HT0 carry.
`ownerStartAt_spec` supplies the matching seek and high facts
from the same fixed input. The `higher` field of
`offerInputs` is witnessed by the eligible paid offer itself.
The deterministic observation applies to those arguments and
the returned execution. The key and hash equalities rewrite
its result to the exact `PaidInactiveSuccess` target.
`paidInactiveSuccess` supplies the deterministic theorem
directly as the observation argument.

The two declarations print their axioms. This source audit
records neither a VM check nor resolution of any build
dependency.
