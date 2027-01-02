# Compression blocks on a classified lower HT tape

Let an actual lower HT request at `s` have the classified tape `qs = B ++ L`,
where `B` is its common builder tape and every entry of `L` carries the
current row label. Then the compression charge of `qs` is
`LowerLeaf.All.blocks l + L.length`. The charge includes repeated requests.

For the builder, take the existing four ordinary entry instructions from
`s` and the native `Leaf.build_prefix` from the resulting leaf state. Their
concatenation is a stopped trace from `s` whose query list `B'` contains only
one-block requests. Its list length is the installed builder count. The
`Builder` witness for `B` has the same length and is a stopped trace from
the same state with the same hash. Compare the two trace-prefix equations
at the sum of their fuel lengths. Both query lists prefix the same full
list, and their equal lengths give `B = B'`. Thus every element of the
recorded `B` is one block.

For the row-labelled list, a multi-block request has `q.1 ≠ 0`. Its packet
kind is then either framed or other. Neither kind gives an HT or owner
address and the offer parser also returns none when the request is framed
or has `q.1 ≠ 0`. Therefore `row2752 q = some a` implies `q.1 = 0`, making
its block charge `q.1 + 1 = 1`.

Additivity of `listBlocks` now gives the claim. At a raw timed endpoint the
actual compression difference is this sum. For a scheduled first stop at or
before a timed endpoint which is itself a stop, monotonicity gives the same
sum as an upper bound. The search-list length still needs the physical
site-count argument before it can be replaced by the ideal tree and offer
costs.
