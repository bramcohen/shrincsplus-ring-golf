# Retained bank across a skipped canonical scan

Keep the exact ordinary tail of `edgeKept` on the skip alternative.
The prefix from the actual scan state has the twelve preparation
instructions and the single hash. If the digest picks nothing, the
existing `route` and `skip_steps` reach the successor scan. If the
digest picks an excluded place, `route`, the history jump and check,
and `restore_steps` reach it. In both cases use the same native
`Steps` that gave the kept-state theorem in the original proof.
Their endpoint is the `ScanKept` returned by `direct_exact` or
`marked_exact`. The successful selector alternative is impossible
under `selectPhys = none`.

Suppose the current canonical cut and the next one are both live.
The next payment count is either the current count `j` or `j+1`.
Its active inequality therefore implies `Active (i+1) j`, which
is the premise of the physical skip edge. Thus the retained edge
has an actual successor state at a time `b` strictly greater than
the originating cut time `c`. With the original run unfinished at
`c`, apply the evaluated execution split, `LogCap.call.execute`,
and the ordinary steps. The run is unfinished at `b`, the state is
the kept state, and the block count at `b` is the count at `c` plus
one. This derives the bound from the actual scan's one-block HASH.

At `b` the next-index Ready has level `j`. `no_mid_scan` excludes
any actual Ready for that next index at an intervening time, at
either of the two candidate levels. If the canonical next cut were
before `b`, its live Ready would contradict that exclusion. Since
the canonical next cut is below `CYCLE_LIMIT`, this proves `b` is
below the limit too. Now `Cuts.next_at` with the physical kept Ready
and the exclusion identifies the canonical cut time with `b`.
The `BankFrom` property of the kept state transfers to that exact
state. It depends on the state and tree, so the proof need not show
that a separately chosen history equals the history used by the
physical skip proof.

This covers only the no-payment branch of bank preservation. The
paid branch needs a native failure continuation to the next scan,
and a scan-free prefix that extends through its first twelve
ordinary preparation instructions, or an actual terminal continuation
when there is no next live cut.
