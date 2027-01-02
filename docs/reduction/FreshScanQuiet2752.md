# The installed scan is quiet up to the stage entry

At a live cut at time `a`, every time `a + k` for `1 ≤ k ≤ 13`
has PC `0x1238 + 4*k` in the evaluated sign run. In particular
none of those times can be ready for the next cut, since `ScanAt`
requires PC `0x1238` at every ready level.

The code window is the counter copy followed by `scanCode`, as
given by `Signer.Scan.Log.body_at'`. Its first twelve words are
ordinary straight-line instructions. For each `k : Fin 13`, use
`symRun` at fuel `k` on that small code window, starting at
`0x1238`. The result has exactly `k` steps, the constant PC
`0x1238 + 4*k`, and empty obligations. This is a finite check of
the symbolic interpreter on 13 prefixes. Apply `symRun_sound`
and `Steps.execute` with remaining fuel zero to transfer the
computed PC to any actual starting state at the live cut.

For step 13 use `LogCap.call` followed by its HASH, at remaining
fuel zero. The call is valid from the current `ScanAt` and the
post-HASH state has PC `0x126c`, independently of the reply.
Split the evaluated run at time `a`. Openness follows from the
live cut; charging the continuation leaves its state and PC
unchanged. Thus the local twelve prefixes and the HASH transfer
to the global run. This proof does not need a hash transcript
assumption or an enumeration of any replies.

Under termination by `CYCLE_LIMIT`, `scanTime_live` identifies
the initial stage time with `a + 13`. Use the scan prefix above
for earlier times and `no_abort_before_stop` after `scanTime`.
For the latter implication require that `abort` holds whenever
the running PC is `0x1238`. This proves the strict quiet
interval `QuietBefore` through any reached first stop. The
endpoint can still be a ready retry and is classified separately.
