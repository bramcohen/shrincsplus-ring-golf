# Independent check of the capped row and tail inputs at 2,752

Scope: `SignLogCapPrefix2752` and `SignLogCapTail2752` on
`bramcohen/carbon-a1-caprows` (3f991524b2), and
`SignLogCapNondraw2752` and `SignLogCapSlotCouple2752` on
`bramcohen/carbon-a1-caporders` (1554cf5e30). I read the statements only.
A clean build shows that the proofs check. It does not show that the
premises can hold. Each section below is one finding.

## 1. No premise is vacuous or circular

The checked inputs are `CapStageModel` (`loaded`, `compose`, `guarded`,
`replay`), `ActiveCappedRows.first`, `HasCappedRows`, `CapActualCover`,
`CapRowInput`, `CappedFirstPass`, `TreeModel`, `RootModel`, the `supply`
argument of `capReached_of_rootModel`, and the slot events of
`owner_coupled_capEvents` and its HT0 and upper variants.

None of them restates `cap_tail_lt`. The conclusion is a bound on
`Pr[good key ∧ output = none]`. The premises are pointwise implications
(`CapActualCover`, the `sim` and `cov_*` arguments) and per-row
probability bounds. Each per-row bound is a field of `CappedFirstPass`
or the conclusion of a proved theorem, so none is assumed.

Every structure with a probability field cannot be satisfied by a
trivial choice. Take `RootModel` with `rootOf` never `Good`: it makes
`sim` vacuous, but `CapEvents.old` then needs `1 ≤ Lcap`. Take
`E_slot = True` in `cov_old`: it fails `Owner 722181 (profile u)`.
The free `carry` in `sim` is a function of the nondraw part `z` only.
The offer draws are independent of `z`, so the `lost` bound must hold
for every carry value.

## 2. All machine content sits in `CapActualCover`

`CapStageModel` and `HasCappedRows` are satisfiable by a stage family
`S` that always succeeds: `s3`, `s2` and `s1` return `ok = true` with
no queries, and `s0` returns `some`. Then `failedAt` is false, and
`CappedFirstPass` holds with `B` false, all bad events empty and
`nOffers = Ncap`. Such an `S` is also `Guarded` and meets
`ReplayFacts`.

This is not a defect. `cap_tail_lt` takes `stage`, `rows` and `work`
with one shared `visit`, and `compose` forces `visit = S.compose`. An
optimistic `S` makes `CapActualCover` false on the real signer: the
model then gives up only when no index in the whole window is
selected. A pessimistic `S` makes the rows false.

The consequence is for review. Any producer of `CapActualCover` must
be checked against the same `visit` that the `CapStageModel` instance
uses. Its proof must show model-machine agreement up to success: at
each index the machine selects exactly when `selectPhys` does, and a
model `.inr` outcome means the machine exits with `.success`. One
direction is enough. Machine `output = none` implies a model give-up,
which is the contrapositive of the above.

## 3. Termination is a separate input, and `CapActualCover` needs it

`Submission.Termination` requires
`(evalWithAnswerFn hash (run program input)).cycles < CYCLE_LIMIT` for
every hash and input. `CapActualCover` and `ActiveCappedRows` are
coverage and probability statements and say nothing about cycles.

The dependence runs the other way. `Submission.run` returns `none`
when execution is cut off at `CYCLE_LIMIT = 2^36`. So
`CapActualCover` fails on any tape where the model succeeds but the
machine runs out of cycles first. Its producer should therefore take
the universal cycle bound as an input. That bound is worker 8's
`SignLogCapTermination2752`.

That plan prices a scan index at 1 block plus 470 ordinary cycles,
which is 600 cycles at 130 per block. `SignLogSkipFrame2752` measures
a skip at `c ≤ 555 d + 3` cycles over `d` blocks, so the scan price
covers the measured skip. The plan's total leaves 1,701,894,336 spare
cycles, 2.5% of `2^36`. It is still conditional on the `entry` and
`paid` segment ceilings, which are not proved.

## 4. `Guarded` is stricter than `ReplayFacts.loc`; check it on the image

`ReplayFacts.loc2` lets stage 2 read `C ∪ R 3 q ∪ R 2 q`, and `loc1`
also allows the stage-3 and stage-2 rows. `Guarded guardAt` permits
stage `k` to query only rows with `row2752 = some (addr k p)`, plus
unindexed non-message queries. It also forbids the message tag 3.
`zones` derives `loc` from `Guarded`, which is consistent.

`Guarded` is the premise that has to hold on the signer. It holds if
each HT stage receives the upper stage's result through the carry `O`
and never re-hashes an upper-row node, and if no stage re-hashes the
message: the digest arrives as the argument `a`. I did not check this
against SignerLog.image. The stage producer (`CapStageModel.ofLocations`)
needs it as a stated image check.

## 5. The counter adapters match `Cap.Live`

`active_of_live_counters` needs `0 < n ≤ 2^25`, `0 < k`, `k ≤ 15` and
`2^25 - n < bound (15 - k)`. `SignerLog.Cap.Live` supplies them as
`fuel`, `slot`, `paid` (`count + k = 15`, so `k ≤ 15`) and `open`.
Both modules define `bound j` as `2^25 - j * 2^21`.

`readyCap_to_readyPhys` maps the capped state `(i, j)` to the
26-slot `ReadyPhys (remFuel i + 1) (26 - j)`. Since `j < 15`, the
slot count is between 12 and 26. The old 26-slot row producers
(through `ofReadyPhys`) therefore apply unchanged. The model loop
`loopCapAux` uses salt `base + i` and the test `j < 15 ∧ i < bound j`.
This is the same condition as the machine guard
`LogCap.guardPC i j` (`Active i j`).

## Open items for producers

* `CapActualCover`: needs the universal cycle bound (§3) and full
  model-machine agreement with the `visit` of `CapStageModel` (§2).
* `Guarded` on the real stages (§4).
* The `14` in `lost … 14` (`SignLogCapNondraw2752`) is the per-stage
  refusal count. I did not trace it to the 15-payment cap and report
  no finding on it.
