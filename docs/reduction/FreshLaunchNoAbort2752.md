# No abort during the ordinary fresh launch

Let `a` and `b` be times on the evaluated signer. Suppose
the run is open at `b`, its block counts at `a` and `b`
agree, and its PC at `b` is outside the scan window
`{0x1238 + 4*k | 0 ≤ k ≤ 13}`. Then no time in `[a,b]`
is terminal or at the scan entry. For terminality use
`runOpen_down`. If an earlier time `u` were at the scan
entry, consider whether `u+13 ≤ b`. If so, the one-block
scan theorem and monotonicity give
`blocks(a) ≤ blocks(u) < blocks(u+13) ≤ blocks(b)`,
contradicting the unchanged count. If `b < u+13`, the
scan prefix at offset `b-u` places the endpoint PC in the
excluded window, again a contradiction. The same argument
covers `u=b`, with offset zero in the second case.

`paid_launch_of_fresh` supplies exactly this zero-block
interval from the post-HASH time through the evaluated
HT2 request. The request PC is `treePC .ht2 = 0x4d18`,
and the endpoint lies strictly before `CYCLE_LIMIT` by its
openness and installed termination. Thus none of the
three `installedAbort` conditions can occur during the
launch. The comparison does not require a per-instruction
PC proof of the intervening ordinary paths. It leaves
the separate question of whether any earlier state
meets the HT2 pass test.

The same invariant applies to a successful ordinary
handoff ending at the next typed request or owner ring.
These endpoint PCs also lie outside the scan window.
The proof does not establish absence of an abort while
the charged search body is still issuing blocks.
