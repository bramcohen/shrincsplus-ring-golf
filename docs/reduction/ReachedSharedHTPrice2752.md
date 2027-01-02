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

## Exact stage split for the pending physical bounds

The installed shared stage has `s : Fin 3` and `n < s.val`.
Consequently `s.val - n` is either `1` or `2`; this is exact
natural-number arithmetic from `s.isLt` and `n < s.val`, with no
probabilistic estimate. The first case selects the HT0 one-cylinder
ordinary theorem, and the second selects HT1. The numerical constants
in their successful-cost premises are **measured by reading the exact
Lean statements** in `SignLogCapMomentSharedHTPrice2752.lean`: HT0
uses `570411` fixed blocks and `898520` offers; HT1 uses `917683`
fixed blocks and `1090041` offers. These are source constants, not
machine timing or memory measurements.

For each case the remaining worked implication is: identify the
physical `pass` event and actual block `cost` with the oracle-coupled
tree and offer tape; show its successful cost is at most the stated
fixed charge plus `triesUsed` plus `WShape`; apply the corresponding
one-cylinder ordinary theorem; then supply the two separate defect
mass bounds to `installed_shared_ht_prices`. The installed hard cap
and `FailC ↔ ¬ PassC` are already proved there. The physical ordinal
request, successful-cost comparison, and both defect mass bounds are
named gaps; this stage split alone does not assert any of them.
