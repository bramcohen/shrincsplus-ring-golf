# Recover the passes of a shared prefix from the recorded failures

Fix the startup state `v) and the actual hash `h). The normalized lower
models used by the physical A5 comparison give three propositions for a
place `p`.

- `Passed2 p` means the HT2 base run with target zero reaches its
  `successPC`.
- Define `target1 p` by reading the normalized chosen HT2 result
  at target zero. `Passed1 p` means the HT1 base run with that target
  reaches its `successPC`.
- Define `target0 p` by reading the normalized chosen HT1 result at
  `target1 p`. `Passed0 p` means the HT0 base run with that target
  reaches its `successPC`.

The dependencies follow directly from `baseAt` and `chosenAt`.
`Passed2` depends only on the top coordinate. `target1` and
`Passed1` depend only on the suffix pair. `target0` and `Passed0`
depend only on the branch triple. In particular the owner leaf
coordinate cannot affect these three pass tests once the branch is fixed.

For an actual failed paid attempt at `(p,f)`, retain the normalized
pass facts for every row above `failureRow f`. The actual case split
in `a5_stage_chain_of` provides them before advancing to each
successor entry. If a later `Both` witness represents this record
by a different place with the same failing address, the facts remain
valid. A third failure has no earlier pass to transport. A second
failure has a matching suffix, enough for the top pass. A first
failure has a matching branch, enough for both earlier passes.
An Owner failure records the full place.

Assume the historical invariant that all records before a live cut
carry these pass facts under the same startup and hash. It is empty
at cut zero, unchanged on a skip, and extends by the facts from the
actual paid chain when it reaches a live retry. At the next cut,
common-memory failure-address equivalence transports the invariant to
the chosen history, without requiring equality of its place list.

Now consider a successfully selected shared place.

- At stratum 2, the witness record agrees on the top coordinate.
  That record cannot be a third failure, since the selector would
  exclude the place. Its top pass applies to this attempt's HT2.
- At stratum 1, the witness agrees on the suffix. It cannot be a
  third or second failure. Its two earlier passes apply to this
  attempt's HT2 and HT1, including the same normalized HT1 target.
- At stratum 0, the witness agrees on the branch. It must be an
  Owner failure, since any earlier failure at such an address would
  exclude the place. All three normalized passes therefore apply.

This forces the physical shared prefix to attain its designated
request, using the actual A5 matched handoffs. It rules out early
row failure as a reason the physical prefix ends before that request.
To rule out an immediate failure in the scheduled observation, also
exclude any earlier alternative Ready or reject candidate and obtain
the fuel inequality for the physical request. A complete paid tape
with its no-message property excludes earlier Ready candidates.
A known positive query at or after the physical request excludes
an earlier reject by the stable reject clock. Total termination at
the global cycle limit supplies the strict fuel inequality for an
actual open request.
