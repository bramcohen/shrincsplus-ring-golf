# Terminal replies from the fitted physical chain walk

In the reader source, `TopReplay.Scheduled r H physical` refers to
the walk using `mixed r H`. It says a classified query visited on
that walk has physical reply `H q`. To apply the canonical
terminal theorem, the walk used for placement and the walk
appearing in this premise must be identified.

For a snapshot `u`, set `H := u.placed hb`. The all-tree walk
of `H` equals that of `mixed u.raw H`. Use the existing
`UpperWalk.onList` trace comparison. Every query on the placed
walk is either classified, in which case mixing leaves its reply
unchanged, or a coefficient query. On coefficient queries
`UpperWalk.placedAt` identifies its reply with the raw table
reply used by mixing. Hence, with the following premises,

```lean
sch : TopReplay.Scheduled u.raw (u.placed hb) physical
seen : q ∈ queryList (TopReplay.mixed u.raw (u.placed hb)) (allTrees 0)
tag : cls q = some (endpointClass l n i j)
```

the physical reply equals `u.reference hb (q_end l n i j)`.
First apply scheduling to replace the physical reply by `H q`.
Transfer membership to the placed walk and then apply
`terminal_placed` at the snapshot reference.

There is also a version for an arbitrary fitted source table
`H`, using `u := UpperWalk.undo r H D` rather than a
preselected measured snapshot. Here `UpperWalk.sameWalk`
already identifies the two walks and `undoPlaced` identifies
`H q` with the placed reply at the classified query.
Terminal placement again gives the normalized endpoint reply
in this reconstructed snapshot.

The current `posteriorSourceWith` uses `u.reference` for its
source hash and takes its packet map from `u.placed`. The value
and occurrence facts above do not identify the reference as the
placed table. A one-class model with distinct distinguished
and true addresses and words 0 and 1 illustrates the issue:
placement transposes the values, although the constant true
address and the packet map can agree. Using the fitted-source
version therefore leaves an exact compatibility condition
between its inverse-walk reference endpoints and the measured
snapshot's reference endpoints. Alternatively, a consumer
built with the placed table needs its own fitted attachment and
must preserve the already established pair and frame laws.
