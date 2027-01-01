# R.8 forward tag input audit

**Verdict SOUND for the constructor with its explicit selector.**
I compared `ReaderForwardLeaves2752.tagInputs2752` at the recorded
revision `6d3d379e0c` with `752b4c1cab`. The constructor, its
representation supplier and its `TagInputs` projections match
between these revisions by source comparison.

The constructor fixes a one-point prior draw and the block that
finishes immediately on the table. The same choices define
`forwardLeaves D hb C`, so the selector's leaf index is
definitionally the one used by `tagInputsOf`. The `Z` field is
`Root.Leaf` of that draw and block, with the finite instance used
for its law. The `L` field is `TagLaw.leaves` at those same
inputs. Its represented law is
`avgKeys nu (Experiment.original D)`. The supplier compares the
point mass at `(raw,sk,y)`: the original table and secret key are
uniform and independent, while `nu` supplies the installed raw
measure. The computation in `sampler_point` uses the layout and
fiber factors of the raw prior, and `mass` gives that same point
mass for the leaf law. Thus the constructor's rep field refers
to the law required by `TagInputs`.

The constructor's exact return type is `TagInputs D Ut Us Ub Uo`.
Its `T` projection applies `Leaves.tags` using the selector on
positive usable leaves for the same product-failure predicate.
The result is `Tags (RawTable × Experiment.Seed D) g.Z`, with
`g := tagInputs2752 D Ut Us Ub Uo hb C sel`. This is the object
named by R.8. The sampler representation is preserved when the
normalized selector draw decorates a leaf. The projections for
representation, live implies usable and positive usable mass
implies live belong to R.9–11.

For the installed instantiation the four rows must come from the
same fixed `paidBase hb input` and its constant row adapters as
in [ReaderPosterior54Repair2752.md](ReaderPosterior54Repair2752.md).
The hb and C parameters on `forwardLeaves` are unused by the
pre-selector law. Agreement of the failure predicate with the
physical rows comes from the row arguments and the chosen
selector. The unit selector illustrates the abstract constructor
and leaves the R.13.2.2 concrete selector obligation open.
Keep that checklist dependency.

The source prints axioms for `tagInputs2752`. No VM or axiom
report was obtained during this audit.
