# Issued bytes at the signing fuel limit

[`Issued.from_entry`](../src/SignIssuedRun.lean) takes a
[winning signer execution](SignerWinningVerifier2752.md) and a fixed-HASH run
from the actual signer input to its starting state. The prefix uses
`j` blocks and the issued path uses `b`, including the last offer.
The result bounds the signer’s reported compression count by
`j + b`, even on a fuel cutoff.

## From a path to the submitted program

[Issued.prefix and issued_fuel](../src/SignIssuedFuel.lean) compose
the two executions under the same hash. Running with extra fuel
gives the final emitted bytes. Monotonicity bounds both charges
at every smaller fuel value. If the smaller run finished, stability
under extra fuel identifies its entire final state and costs.

[Readback](../src/SignIssuedReadback.lean) applies these facts at
`CYCLE_LIMIT`. The actual sign call has two possible results.

* It returns the 2,752 bytes at offset 80, with the exact final state,
  cycle count and compression count of the issued run.
* It returns no bytes because it is unfinished. Its observed cycle
  count is at least the fuel limit, and the supplied sufficient
  instruction allowance exceeds the limit.

A sufficient instruction allowance within the limit or a strict
upper bound on cycles below it proves the first result. The same
conclusion follows when the observed cycle charge is below the limit.

## The honest run

[Readback.honest](../src/SignIssuedHonest.lean) characterizes success
of `images2752.honest sk m` on this path. Signing must finish, key
generation must return a public key, and the reference computation
on those decoded fields must return that very key. The verification
call then accepts with exactly 2,257 compressions. This uses the
digest, selected position and fields read from the actual issued
signature.

Establishing an issued path from the initial state, ruling out
cutoffs on all such paths and proving the reference key equality
remain separate obligations.
