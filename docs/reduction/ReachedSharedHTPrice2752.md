# Prices on the reached installed HT classes

Fix a shared class `(i, j, c, s)` from `InstalledSharedStages` and a stage
`n < s.val`. Write `obs`, `reach`, `pass`, `fail` and `factor` for the functions
in that definition. For an observation `z`, let `E(g)` mean `obs n g = z` and
`reach n g`, and put `k = s.val - n`. Here `k` is 1 or 2, with 1 selecting HT0.

The following gives both price inequalities of `InstalledSharedStages` at
this stage. Suppose that for each witness `g₀` in `E` there is a good event
`G` for which the following three bounds hold on the cylinder with coordinates
`sharedStageCoords` at the stage start of `g₀` and values `g₀` there:

1. The `pass ∩ G` weighted mass is at most `htOrdinaryQ k` times the cylinder
   mass. The HT0 or HT1 theorem in `SignLogCapMomentSharedHTPrice2752` produces
   this bound from the ordinal request and first-hit cost witness.
2. The `pass ∩ ¬G` mass is at most `stageBadQ k` times the cylinder mass.
3. The `¬pass` mass is at most `htFailureQ k` times the cylinder mass.

If `E` has no witness, both weighted sums and the class mass are zero. With a
witness, `shared_stage_cylinder` identifies this cylinder with `E`. In its
forward direction the observation equality follows by composing the two
equalities with `z`. In its reverse direction the witness has observation
`z`, giving membership in `E` from the equal observation and the earlier
passes. The canonical `onTables` fields of the entry predicate reduce to
`liveAt` and `kindAt`.

For every `g` in `E`, reach supplies the original live and shared entry plus
all previous passes. The installed block cap bounds the actual cost in
`factor n g` by `hardBlocksHT (k - 1)`. Raising the block rate to that cost
therefore gives a bound of `hardPrice k`. The three conditional bounds and
this pointwise inequality give `stageA k` and `stageF k` by
`shared_ht_stage_split`. At the first stop, `FailC` is equivalent to the
complement of `PassC`, by `shared_stage_fail_iff_not_pass`. Substituting this
equivalence inside the sum converts the failure estimate to the actual
failure event. The definitions of `sharedBackA` and `sharedBackF` give exactly
the corresponding stage coefficients because `n < s.val`.

This leaves the ordinal cost witness and the two defect mass bounds for HT,
the separate Owner estimates, and the level-14 local successor exclusion.
