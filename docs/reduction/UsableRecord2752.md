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

## Exposed data

The private fine record `RecordMap` and the exposed row record B₀ give
two ways to recover the same mask. The fine record keeps the key record
and all table entries on `readCells`. For fixed endpoints a constant
key record with K = Unit suffices. In general the private key record
need not appear in B₀.

For the exposed record, `RowsPremise` factors all four row predicates
through `record`. At every upper address the existential over completions
agreeing on F is equivalent to the predicate at x itself, by row
congruence in one direction and the witness x in the other. The owner
case also tests that the three upper addresses are clear. Therefore
these four predicates determine the entire mask of `W2752`.
See [the reconstruction proof](ReaderReconstruction2752.md).

| statement | content |
|---|---|
| `Reader2752.decision_factor` | The private fine record determines usability. |
| `RowsPremise.exact_mask` | The row record determines the mask at every key. |
| `RowsPremise.supported` | On joint support the exposed projection gives the same mask. |

In particular §6.2 requires no additional decision bit on joint support.
The separate issue is access to ρ. A representation through a record
alone permits a record as detailed as the identity, so it cannot prove
independence from ρ. The reader enforces the restriction on its rows
by type. The intended application must also construct the specified
coarse exposure and joint law.
