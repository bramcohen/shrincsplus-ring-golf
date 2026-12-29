# The usable flag through a record map (UpperLaw §6.2)

Lean: [Uniform2752MaskRecord](../../src/Uniform2752MaskRecord.lean), used by
`Reader2752` in [Uniform2752SecurityImages2752](../../src/Uniform2752SecurityImages2752.lean).

[UpperLaw §6.2](Uniform2754WorkerThreeUpperLaw.md#62-prices) needs
`U = usable (productFail (L2752 D) W K)` to be a function of the exposed data B. On main before this
change the rows `Ut Us Ub Uo : RawTable → SecretKey → Row` were unconstrained in ρ and sk, so the
claim held only on paper.

## What is proved

The reader now supplies rows `K → Row` with key records `keyRec : SecretKey → K`. The chain sees
them as `W2752rec keyRec Ut Us Ub Uo = W2752 (fun _ sk => Ut (keyRec sk)) …`.

| statement | content | hypotheses |
|---|---|---|
| `productFail_rec_rho` | U is the same at every ρ | none (by type) |
| `productFail_rec_congr` | U depends only on `keyRec sk` and on H at `readCells (layoutDeep D)` | none |
| `mask_measurable`, `usable_measurable` | the failure value and U are functions of `recB` (the note's `rec`) | `RecordMap` |

`readCells L` is every coordinate in some fixed set `F` of the four rows: the fixed set, the upper
blocks and the owner fixed sets.

None of the seven `*_2752` tops in `Uniform2752FinalPTops2752` changes, and neither does any statement
downstream of them; the record rows are an instance. `security_images2752` keeps its conclusion and
passes the instance.

## Named inputs, for the math owner

1. **Identification (`RecordMap.rec_cells`).** The coordinates of H on `readCells` are records of B.
   B is not defined in Lean.
2. **Key coordinate (`RecordMap.rec_key`).** The rows may read the secret key through `keyRec`, so B
   carries `keyRec sk`. The §6.2 claim needs B's paper definition to include that coordinate. B's
   listed exclusions (ρ, H off the records, openings, tests, log, All, win) do not mention it.

`RecordMap` by itself is satisfiable by `recB = id`. The content that is not vacuous is the ρ-free
type of the rows and `productFail_rec_congr`.

## Why `RowsPremise.record` is not enough

`RowsPremise` (UpperLaw §5.1) factors each row predicate through
`record : RawTable × Seed → B₀`, but:

- (a) `record` may read ρ, since `record = id` satisfies its fields;
- (b) it factors the predicate at the counterfactual table `y`, while the mask's `field` takes `∃ y`
  agreeing with x on `F a`, so the mask is not a function of `record (ρ, (sk, x))`.

`RecordMap` is a separate input next to it, which leaves the landed structure unedited.
