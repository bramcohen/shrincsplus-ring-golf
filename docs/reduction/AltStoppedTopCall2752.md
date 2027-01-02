# First-return dependency for the stopped signer at 2,752 bytes

## Submission compatibility

Keep the exact `Alias29.U2752.images2752`, the signature size of 2,752,
all three program images, and the bound `C = 502029`. On #623 f490388a,
`SignerLog.sub_eq : SignerLog.sub = images2752` is `rfl`. The two names
refer to the same installed failure-log image and the same key generation,
verification, sizes and offsets. A stopped-run proof for that image
therefore transports to the approved submission by this equality.

The empty list choice belongs to the Reader's payment proof. The conditional
certificate still needs `ReaderInputs a Q` for every actual adversary and
budget in range, over the very same installed score. Substituting the
empty lists requires the separate scalar comparison for that score.
This first-return argument supplies no scalar comparison.

## Thin interface for the top trace

`SignLogCapMomentWitness2752` currently imports `SignLogA5FirstReturn2752`
to use `BootProof.topCall` in `treeF`, `treeK_eq` and the subsequent
consumer proofs. `SignLogA5FirstReturn2752` also imports the installed
actual-cover and old stopped-driver proof chain through `SignLogA5Cover2752`.
None of the other declarations from `SignLogA5FirstReturn2752` are used
in `SignLogCapMomentWitness2752`.

Move `Alias29.U2752.LogCap.BootProof.topCall` into a thin module importing
`SignEntry2752`, `SignLogImage2752`, and `Uniform2752KeygenLaunch`.
Move the unchanged `SignerLog.HT3Clear.returnedPC` definition into that
module as well. The top trace needs the predicate, and importing the old
first-cut module just for it returns a boot proof subtree. The first-cut
module can import the thin definition under the same name.
The replacement body is the same machine run, with the initial-state
helper expanded:

```lean
noncomputable def topCall (sk : SecretKey) (m : Message) :=
  KeygenPath.selfRunUntil SignerLog.image SignerLog.HT3Clear.returnedPC
    CYCLE_LIMIT (Signer.Entry.treeState (initialState SignerLog.sub .sign (sk, m)))
```

The old predicate `SignerLog.HT3Clear.returnedPC` unfolds to
`fun s => s.pc = 0x1010`. The old argument `LogCap.tailEntry sk m`
unfolds to `initialState SignerLog.sub .sign (sk, m)`. These are
definitional equalities. The new body is convertible to the old body at
every key and message, using the same `selfRunUntil`, image, start state,
stop predicate and fuel. The original declaration name remains available
via either importing path. Existing consumers of `topCall`, including
`top_call_trace_with_boot`, continue to assert the same stopped state,
ordered calls, successful seed prefix and miss register fact. Their
proofs require no new transport theorem.

The stopped PC does not establish the first-return trace facts on its
own. They continue to come from the existing `top_call_trace_with_boot`
proof. The other direct importer of `SignLogA5FirstReturn2752`,
`SignLogA5WalkCover2752`, still needs the cover proof family. Measure the
dependency cut jointly with the new termination and completeness suppliers.

## Independent cover boundary

The existing `CapActualCover.ofStopped` consumes the implication from a
physical missing output on a real root pair to a stopped capped scan.
Given `Returned.initialKept`, replay the old `Returned.stops` case split
using `issueFuelKept`. If the stopped test is true, the goal is immediate.
Otherwise its Boolean negation is `Issues` at the original zero indices
and empty history. `issueFuelKept` yields success within `reserve 0 0`.
Compose it with the initial `ExitLink` using `reserve_room`. This yields
physical sign success at `CYCLE_LIMIT`, contradicting the missing output
via `sub.run_output_eq_none_iff`. Applying `ofStopped` to this implication
requires a `Returned` witness for each real root pair, and the banked
paid-progress premise must cover every `ScanKept` used by the induction.

The existing banked helper imports enter the old `A5Selected` proof through
both `RetainedBankSelected` and `A5Edge`. Reusing those imports as they stand
would keep the case tree that the stopped-signer route aims to retire.
The thin `topCall` definition is independently transcribable. The complete
cover route still needs a common physical launch witness, failed-step bank
preservation, successful issuance, and restart progress at the exact bounds.
