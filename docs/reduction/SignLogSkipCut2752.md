# First live cut after an installed skip

## Approach

Use the exact scan preparation and the ordinary skip route from
`SignLogCapIssueRoute2752`. Characterize prefixes from the scan entry using
its straight-line code. Apply the characterization both before the scan
query and to any purported scan entry during the post-answer route.

## Estimate

Estimated proof size is one short code-window lemma, one ordinary-step
split lemma, and one cut transport theorem. Checking the small code window
is independent of the table size and the number of prior live cuts.

## Worked argument

Measured from `SignGateHash.Ready.call` and the installed words in
`SignLogRoute2752`, the scan starts at `0x1238` and reaches its HASH at
`0x1268` after 12 ordinary instructions. The word offsets 0 through 11
contain only ALU instructions and stores, so at each successful ordinary
step the PC advances by four. Offset 12 contains ECALL. Thus any ordinary
segment starting at `0x1238` has length at most 12 and at length `k` its
PC is `0x1238 + 4*k`. For `0 < k ≤ 12` this PC is distinct from both
`0x1238` and the rejection PC `0x136c`.

An actual skip uses one compression, measured from the `LogCap.call`
block count, followed by an ordinary segment to the same-level `Cut`.
The endpoints of that ordinary segment have PCs `0x126c` and either
`0x1238` or `0x136c`, as measured from `reply` and `Cut`. Suppose a
strictly earlier state in that segment were at `0x1238`. The remaining
positive ordinary segment would then start at `0x1238` and end at one of
the two excluded PCs. This contradicts the code-window check. The
straight-line preparation also excludes any later ready state before the
HASH. At an active endpoint, the saved count at `0x18d8` reads `j` by
`ScanAt.paid`, which rules out a ready state at `j+1` there.

If the same-level endpoint occurs before the fuel limit, the cut search
therefore chooses that endpoint when it is ready. When the guard rejects,
the guard rules out an active successor at `j`; increasing the paid count
only tightens the guard, so it also rules out `j+1`. The rejection suffix
uses zero blocks by `LogCap.reject`. If fuel stops
before the endpoint, all remaining compressions are bounded by the one
scan compression using monotonicity. These cases give the fee increment of
at most one and the next live status of either `none` or `some j`.
