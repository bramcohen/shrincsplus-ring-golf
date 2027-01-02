# Conditional grid bound on the seeded Reader population

This note gives the exact conditional assembly for `R.13.8.1.u8`. The target is
`ReaderInstalledSeededBounds2752.seededGridBounds` on the installed log signer.
The source revision for the types below is green-base `309123b2b0` with the
seeded Reader merge `deb69f2442e879c013cede0d1d86a9e93d8804f7`.

## One population throughout

Fix `a`, `Q`, the bound proofs `low : 380724 ≤ Q` and
`hi : Q - 2 ≤ 2 ^ 127`, a signing `input`, the forward-leaf selector
`sel`, and a `TagLeafProjection proj`. Let `D = domain a Q`,
`hb = bank a Q`, and `C = paidBase hb input`. Put

```
Ut := fun _ _ => Ut₀ hb C
Us := fun _ _ => Us₀ hb C
Ub := fun _ _ => Ub₀ hb C
Uo := fun _ _ => Uo₀ hb C
tg := tagInputs2752 D Ut Us Ub Uo hb C sel
F  := productFail (L2752 D) (W2752 Ut Us Ub Uo)
```

Choose one `S : ConcretePopulationSpec a Q input sel
  (proj.panels D tg.T)`. All premises below refer to this same `S`.
In particular the member table is `S.memberTab`, the rows are `S.rows`,
the drawing is `S.B`, and the finite space is `S.P.space (Q - 6)`.
The fee is evaluated on `S.B` and its exact `WalkGates.installedGridData`.
No step substitutes a second winner population or independently chosen
catalog.

For the seed-refined source of `ReaderSeededSharedPopulation2752`, take
`sel = seededSelector a Q input`. The projection supplied by R.12 must have
the same leaf as `tagLeaf (seededRecord a Q input) desks`. Its panel family
then equals `seededPanels a Q input desks` pointwise by unfolding
`TagLeafProjection.panels` and `ReaderLeaf.physical`. Transport the
`ConcretePopulationSpec` along this equality to use
`seededSharedPopulation a Q input desks b₀ d f menu point complete` as `S`.
The existing `winnerDirectSpec` uses `S.winnerSpec f ordered` and therefore
does not provide a spec on these shared rows without an equality of the two
populations. The direct record construction below preserves the shared
catalog and accepted predicate.

## Exact conditional statement

Let `spec : ConcreteDirectSpec a Q low hi input sel proj S`. Its fields are
evidence on this one population. The principal fields are issued evidence,
direct agreement, upper rows and ranks, three event families, a common
suffix fee and mark, the machine release, and the local pool count. Set

```
h := remainingReaderHypotheses_of_spec spec
H b₀ := boundsOpenOfInputs h b₀
```

The theorem is, for every `b₀ : tg.T.B`, the following exact type.

```
GridBounds F tg.T Q
  (slots tg.T a Q (proj.panels D tg.T) b₀) tg.hu
  S.B.usable (S.B.score a Q) h.fee h.η
```

Its proof term is `(H b₀).bounds`. This states the installed grid bound
with the score, fee and event from the same drawing. It is conditional on
the displayed `ConcreteDirectSpec`; the theorem does not produce that
record by itself.

The intended constructor for `spec` starts with supplied evidence for all
its fields and sets `h_issued` to
`seededSharedPopulation_issued a Q input desks b₀ d f menu point complete`.
That theorem requires the shared catalog and the same `S.rows`, `S.back`,
and `trials a Q`; replacing only the accepted predicate would lose the
shared receipt table. The remaining field values must refer to the same
`S`. In particular `h_usable_tag` uses `S.tagRow`, `h_suffix_fee` and
`h_suffix_hit` use `S.obsHead`, and `h_machine` and the local pool count
use `S.B.suffix` and `S.B.labels`. Their suppliers are separate R.13.7,
R.13.5 and R.12 obligations.

## Composition proof

First, `remainingReaderHypotheses_of_spec` constructs the exact
`RemainingReaderHypotheses a Q input sel proj S`. Its `GD` and `Tf` are
the installed grid data and table of `S.rows`; its `hΔ` and `hgate` are
the defining equations for this draw. It passes the issued record,
direct cache and readout through without changing `S`.

Second, `boundsOpenOfInputs h b₀` sets its tag to `gridTag` of
`S.tagRow` and its observation to `gridObs` of `S.obsHead`. Its count
comes from `S.count` and its atom count from `S.rowCount b₀`. The
`source_counts` part uses `h.fee + ind h.η`; the path part uses the same
`h.fee` and `h.η` with the population `hI_pop` and `hL_pop` inequalities.
Thus its output has the exact `GridBounds` indices written above.

Third, `BoundsOpenHypotheses.bounds` combines the count, source and path
fields. Its source field uses `panels_service` on `proj.panels` and
`suffix_bill` on the supplied fee and mark. Its path field uses
`installedPath2752_gridData_pop` and the agreement supplied by the
issued evidence. No extra law, replay or numerical estimate is inferred
by this final application. They occur in `spec` or the earlier
`ConcretePopulationSpec`.

## Obstruction in the current direct spec

The current `ConcreteDirectSpec.famM` is a
`MiddleFibreFamily S.B (LiveFees.installedZ S.B GD)`. It yields the
aggregate inequality

```
M ≤ readerGamma * Z
```

where `M` is the total installed middle-hit indicator and `Z` is the
total classified middle allowance. The existing proof
`ReaderInstalledLiveFees2752.installedZ_le_installedM` at
`1e436e33b2` gives `Z ≤ M` for the legacy priority classifier.
Since `0 ≤ readerGamma < 1`, these inequalities force `M = 0`.
For a small numerical obstruction, `M = 1` and `Z ≤ 1` would require
`1 ≤ readerGamma`, which is false. This agrees with neon-3's
`R.13.8.1.u5` audit in issue #629, comment 8302328394.

The conditional theorem is valid, but it cannot be presented as an
unconditional installed bound on a population with positive middle-hit
mass. A nonzero middle route needs a revised classifier or an allowance
larger than the event count, followed by a new proof of the per-row
budget and the `eM` transfer. The paper and Lean assembly here expose
that dependency rather than discharge it by an unsatisfiable field.
