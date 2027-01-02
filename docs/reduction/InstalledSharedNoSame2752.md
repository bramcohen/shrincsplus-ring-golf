# The installed shared schedule excludes unchanged Ready at every last-level stop

Use the installed data `top := Top.root Top.scanFull sk`,
`tree0 := treeF sk` and `mark0 := markF sk`. The keyed views in
`InstalledSharedStages` are then definitionally `treeK sk` and `markK sk`.

Fix a reached observation class, a member `g` at stage `n`, and write
`x := (m,g)`. The reached class includes the live and shared equalities
at the originating cut, independently of the previous pass conditions.
The claim is the first conjunct of
`InstalledSharedStages sk m (treeF sk) (markF sk) i j c s`: when
`j.val = 14`, the state evaluated at the end `e (n+1) g` cannot be a
Ready at index `i+1` and level `j.val`.

Let `c₀` be the originating canonical cut time. The stage clock starts
at `e 0 g = e0C g = prefTime s i x`. On the live branch,
`prefTime` selects a witness to an existential that includes the bound
`c₀ ≤ t`, or falls back to `c₀` itself. Thus `c₀ ≤ e 0 g`.
The stage clock is monotone by `Chain.stageEnd_mono`, so
`c₀ ≤ e (n+1) g`.

Apply `canonical_keyed_shared_last_no_ready` at that fuel, with the
actual live and shared equalities from the reached class. No restriction
on the choice of stage, its pass or failure outcome, or its starting
status is required for the exclusion. In particular the physical Owner
stop has the same conclusion as each of the earlier lower-row stops.
The pass and failure power moments remain separate inputs.
