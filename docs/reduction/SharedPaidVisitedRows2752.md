# Every request of a paid failure belongs to a row it actually visited

Number the installed rows HT2, HT1, HT0 and Owner by 3, 2, 1 and 0.
For a paid position `x.p`, let

```lean
def VisitedQueries (p : Place) (lo hi : ℕ) (qs : List Query) : Prop :=
  ∀ q ∈ qs, ∃ l, lo ≤ l ∧ l ≤ hi ∧ permitted (addr l p) q
```

On any native continuation started at row `hi`, keep the existing
timed tape and one of the following two provenance conclusions.

- Success gives `VisitedQueries x.p 0 hi qs`.
- A physical failure handler at stage `f` gives
  `VisitedQueries x.p (failureRow f) hi qs`, alongside its exact
  retry frame and bank.

For a lower miss, the report witnesses already give
`heapAllowed x.p l qs`, which is permission at the single row
`judgeIndex l`. Inspecting the three layer constructors shows
`failureRow (failedStage (lowerRow l)) = judgeIndex l`.
The ordinary zero-return steps preserve the entire query list.
For Owner the existing physical paired `good` witness carries
permission at the leaf address, which is row 0. Preserve that
permission through the empty physical failure branch tail and the empty
packed-success tail. These two cases provide the initial bounds using
the singleton row.

On a lower pass, `a5_matched_handoff_aligned` gives the actual tape
permitted at row `hi`; its successor stage starts at row `hi-1`.
If the tail succeeds, combine the two lists with lower bound 0.
If the tail fails at stage `f`, the tail's upper bound alone is not
enough to derive `failureRow f ≤ hi` when the tail query list is empty.
Keep this inequality explicitly as part of the outcome at each suffix.
For a miss or Owner it follows by the row identity, independently
of the number of queries. On composition the tail inequality gives
`failureRow f ≤ hi-1 ≤ hi`. Every request in the prepended list is at
`hi`; every request in the tail satisfies the previous lower bound
and the larger upper bound. This proves the combined result by
membership in an append. The steps between stages are the same native
handoffs used by `a5_stage_chain_of`.

The original post-scan decode and top launch add no queries. The failure
write, slot test and resume also add no queries, so the range bound
carries unchanged to a live successor cut. As soon as the failure
`(x.p,f)` is recorded, each paid request on the tape satisfies
`RecordedPermission ((x.p,f) :: fs)`. The common-memory transfer then
preserves this permission when the canonical cut chooses a different
history witness. The one originating scan query remains in the
message class.
