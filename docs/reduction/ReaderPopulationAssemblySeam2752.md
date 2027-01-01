# Reader population assembly and the named measure merge

RL-12 and R.13.8.1. The claimed missing merge is
`933f9ac3a28433b16754a85bc9391d00bb11969c`. Its first parent is the
issued-roots tip `4bd0292a0b358d2ffd50306a996db38a8ad262ae`, and its
second parent is the measure tip
`c4d804516f5310f35067771a60a3cdb0227fd9ad`.

The current bundle contains the population theorem at the same
source as the merge. The following four paths have identical blobs
at the first parent, merge, and inspected bundle `5e7369148a`.

| Module | Blob |
| --- | --- |
| `ReaderPopulation2752` | `0e0efcc69fc79b16d6f9d9dd99968c2fb28e4b49` |
| `ReaderGridPPop2752` | `1134c51c62c55f77f8e1eb3495ac637ac123e3a8` |
| `ReaderPopSuppliers2752` | `08f65cbab0a25cd75c6acccad39321a704230831` |
| `Uniform2752ReaderGrid` | `7395b7b39b7f28d43c3456c4b376c6defcb1fb` |

`ReaderMeasureRep2752` and `ReaderMeasureSpace2752` also have
identical blobs on the merge and the inspected bundle.
The existing `gridBounds_of_place_pop` declaration was introduced
at `ad2a89345`. Merging the 51 other Lean file changes from the
named merge is not required to recover this declaration or its
three direct suppliers. I did not merge those unrelated changes.

## Exact boundary

`gridBounds_of_place_pop` returns
`GridBounds F Tg Q z hu Us X fee η`. It constructs the count and
source fields from those two explicit inputs. For the path field,
it applies `installedPath2752_place_pop` to the one service,
suffix and row grid and rewrites `launchDelta` at `Q - 6`.

The explicit arguments include the nonusable count, observed
source bill, the grid gate and key equalities, the keep and sign
continuation contracts, the three hit and seed bounds, the three
mass-transfer inequalities, the pointwise fee bound, and the
three population bounds. The theorem proves the assembly
conditional on those inputs. Its direct source does not prove a
closed installed instance.

In the current certificate route,
`boundsOpenOfInputs` takes `RemainingReaderHypotheses` and combines
them with the count, tag, observation and score of one
`ConcretePopulationSpec`. The corresponding `.bounds` projects
the grid bound for the same population. The remaining concrete
inputs belong to the other R.13 leaves. In particular the
installed suffix fees and marks and the three mass-transfer
families still need their proofs. Neither replacing the local
wrapper nor merging the old branches discharges them.

**Disposition:** the named declaration is already written in the
bundle and has an axiom print. Record its conditional status and
probe `ReaderPopulation2752` with its current consumers, rather
than replaying the old branch merge for this leaf. This is source
and Git-tree verification only.
