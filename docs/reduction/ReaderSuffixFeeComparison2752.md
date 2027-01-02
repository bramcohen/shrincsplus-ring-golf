# Installed suffix fee comparison at the charged indices

The concrete fee field in `ReaderInstalledSuffixBill2752` uses
`rowFee (LiveFees.r6Row S.B GD ⟨i.1, hu⟩) (Q - 6)`.
On the desk side, `panels` is `ReaderLeaf.physical`, and
`ReaderLeaf.paidTag` abbreviates `p.physical.tag pg a q`.
Thus the comparison uses the same `ServiceTag.rateSum` as the row 7
optimum. There is no change of tag evaluator at that seam.

In `ReaderService.MarkCapacity`, using the names from
`Uniform2752NonceTightEdge` and `ReaderLiveFees2752`, the comparison
can be proved with a premise only at charged steps.

```lean
theorem rowFee_le_fullFee_of_charged
    {sz : ShrincsGolf.Sizes} {q : ℕ} (v : Fin q → Snap sz)
    (r : ℕ → Fin 14)
    (charged : ∀ i : Fin (q - 4), 0 < (actionTable2752 (r i.val)).fee →
      route (v (Suffix.idx i)) = Sum.inl 6 ∨
        ∃ k, route (v (Suffix.idx i)) = Sum.inr k) :
    rowFee r (q - 4) ≤ feeTotal v (fun _ => 7)
```

Convert the `rowFee` range sum into the `Fin (q - 4)` sum with
`Fin.sum_univ_eq_sum_range` in reverse. Compare summands. A strictly
positive installed price has one of the two routes in `charged`.
For either route the constant row map gives `floorQ`, by row 6
or row 7 of `actionTable2752`. Apply `(table_bounds _).2.1` to the
installed row. At an index where the installed price is at most zero,
the routed fee is nonnegative by the table validity field, after
cases on the route. Sum the comparisons.

Instantiate `q := Q - 2`. The identity `Q - 2 - 4 = Q - 6` holds
in natural numbers, including a short horizon. Take `v` from the
actual launch stream of the leaf at the initial slot and observation
in `h_suffix_fee`. The target at desk index `Suffix.idx i` then
corresponds to suffix index `i`. For the constant active row 7
desk the fee sum is the right hand side by `total_paid`, and
`fee_independent` transports it to any chosen targets on that row
map.

Full response replay is a sufficient producer for `charged` when
combined with the physical charged-step eligibility rule. The
comparison itself uses only the inclusion of charged steps in the
eligible desk positions. It leaves the installed inclusion as a
premise and imposes no equality on fees at uncharged positions.

## Physical eligibility before replay

[ReaderC2Count2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7fbfce620/docs/reduction/ReaderC2Count2752.md)
proves eligibility on the installed walk. Its pointwise form should use
the following conclusion in `LiveFees`. The upper hypothesis is
stated separately so the result can use a general `GridData`.

```lean
theorem r6Row_charged_ask
    (ω : {ω : Ω // B.usable ω}) {i : ℕ}
    (upperPlain : ∀ q ∈ (GD.U ω).cells, frame q = none)
    (fee : 0 < (actionTable2752 (r6Row B GD ω i)).fee) :
    ∃ q k es rel,
      Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i =
        ((Raw.ask q k, es), rel) ∧
      frame q = none ∧ (q = padding ∨ cached q es = none)
```

If `r6Kind` is none the row is zero and its fee is zero. Otherwise
split the defining classifier in order. In `First`, case split the
run state for its Form cache miss and use `unframed`. In `Star`,
the ask query is `starQuery = padding` and hence unframed. For
`HitMid` and the decoded branch of `HitDQ`, use respectively
`MData.dec_enc` and `QData.dec_enc`. They identify the query with
a ring query whose low byte is 231 by `ring_low`. For `DeepEvent`
use the cache miss in the witness and derive the same low byte from
`deepAt_some` and `deep_low`. For `HitUp` use its cache miss and
apply `upperPlain` to its cell membership. In the low-byte cases
`Alias29.Shortage.Replay.plain` gives an absent frame. On the
installed grid, specialize `upperPlain` using `Physical.upper_low`
on the upper data in the gate at halves zero. Its low bytes are
zero and four.

Suppose the corresponding desk launch is that ask with its history
enlarged as `history o back es`. Padding goes directly to
`Sum.inl 6` in `MarkCapacity.route`. For nonpadding,
`cache_short` transfers the miss. Route then takes the Form branch
or the free branch, giving exactly the two alternatives required by
`rowFee_le_fullFee_of_charged`. This uses an ask and cache
comparison at the charged positions. It has no demand on the
state after the last charged position.

## Obtain charged snapshot agreement from matched paths

The ordinary paid-copy path and the installed classifier path use
the same prepared row when the paid copy is built from `S.d` and
the member and suffix extracted from the grid. With the binders of
`ConcretePopulationSpec`, let `D := domain a Q`, `hb := bank a Q`,
`P := S.P`, and `GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back`.
For usable `ω`, take `z := (P.link (Q - 6)).symm ω`. The exact
equality to prove under `letI := S.memberTab` is

```lean
∀ j, (paidCopy S.d hb Q x).path j =
  Run (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) j
```

Here `x.member = z.1` and `x.suffix = z.2.2.2`. Other fields
of `x` do not affect its ordinary path. Rewrite `GD.Δ` by
`installedGridData_Δ` and unfold `S.B`, `S.P`, and `SignedRow.plan`.
The template uses `GenuineSource.template` for
`source (prepare (compiled S.rows Q))`. Its layer is
`(menu.ordinary seed ordinaryHash).Δ = menu.layer seed ordinaryHash`.
That is the layer used in `paidCopy`. Its tree is the same
prepared tree and both label maps eliminate the `Empty`
coordinate. If the matched copy is built with another direct-data
record, first identify the prepared layers and trees.

Let the desk observation be the matching `paidAtom` and write
`ℓ` for the leaf whose desk matches the paid copy. Require the tree
equality from `VisibleOpening` and the equality of
`(paidCopy S.d hb Q x).lookup` with the opening of the actual
desk game at that atom. Both conditions are at the particular
tag and initial slot. The joined-tape identity gives the
same suffix on the desk. Thus `PhysicalTag.walkViews` for
`ℓ.physical` is precisely `observe (session o ℓ.desk.back w.1, w.2)`
where `w` is the matched target path state. Use `Copy.run_eq_on`
to rewrite `w` to the ordinary paid-copy state and use the path
equality above. `PhysicalTag.views_eq` carries this observation to
the full-horizon launch at `Suffix.idx j`. At a charged ask the
route comparison in the previous section now applies.

This reduces the positive-position alignment to the existing
`Copy.Matches` witness and the tree, observation and opening
identifications. The actual `Matches` and the opening
identification across the installed and desk games remain inputs.

## Choose the matched game before installing the desk

The active slot game is already determined by the tag carry and
failure row. Unfold `ReaderCharge.gameAt` and the active branch of
`slots` in `Uniform2752ReaderPhysical`. The slot has input
`quietScan (leaf b).carry`. In `Slot.selected`, the two game
branches use the input and failures. Neither branch inspects the
optional service, and the active branch of `slots` ignores `b₀`.

With the `F`, `T`, `Q` and `hu` binders of `gameAt`, use

```lean
def tagGame (carry : T.B → Carry point2752) (b : T.B) : Game Answer :=
  (⟨quietScan (carry b), rfl, none⟩ : Slot (Q - 2)).selected
    (F (T.tagKey b)) (hu _ (T.tag_live b))

theorem gameAt_panels_eq_tagGame (leaf : T.B → ReaderLeaf) (b₀ b : T.B) :
    gameAt F T Q (slots T a Q (panels D T leaf) b₀) hu b =
      tagGame F T Q hu (fun tag => (leaf tag).carry) b := rfl
```

Choose `G y := tagGame F T Q hu carries (label y)` in
`matchedCopies` and `posteriorData`, where `carries` is the
fixed tag carry field. The phase that chooses the desk does not
enter this definition. On any observed tag, the construction of
`paidCopy` gives its lookup as `opening (config (G y))` at the
matched head. The displayed identity rewrites the game's argument
to the actual active slot game for every `b₀`. This supplies the
desk-side opening identification above once the tag and observation
have been identified. The equality with the compiled signer's
own digest-derived opening, used to show payload agreement, remains
a separate premise.
