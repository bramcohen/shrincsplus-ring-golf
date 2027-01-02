# R.12.ASM.u4 integration gate

The current main checklist describes `R.12.ASM.u4` as a build and
audit gate: submit the combined installed supplier and downstream
Reader consumer probes on one integration revision, record the axiom
lines, and hand the result to an auditor. Its `TBD-u4` name is a
placeholder, not a missing theorem statement. The legacy
`ReaderTagLeafProjection2752` name corresponds to live source
`Uniform2752NonceTagProjection.lean`.

At `f7c5a800b6a6ca0a5072bf9badc13b17298e115e`, the written
supplier modules provide these results:

```text
ReaderSeededGridFamily2752.seededPopulation_tagged_ready
ReaderSeededOpening2752.seeded_tag_projection
ReaderLiveTagProjection2752.installed_live_projection
ReaderLiveSevenBids2752.exact_seven_result
```

The last two are separate terminal theorems using common grid
premises. `exact_seven_result` invokes `exact_seven_paths`; it does
not invoke `installed_live_projection`. Their source import edge is
not a theorem that composes their conclusions.

At the original integration revision `e5c11975b2300ada59699fe6ee876240ca5fe6d3`,
the linked record source contains
`ReaderLinkedLeafRecordSource2752.paidNodeAt_of_record`.
`ReaderRetainedTipPrefix2752` imports that module but does not invoke
`paidNodeAt_of_record` or `paidNodeAt`; no other `src` module invokes
either symbol. Thus the current downstream probe checks import closure,
not semantic consumption of the linked record. Likewise,
`ReaderLiveSevenBids2752` has no importing downstream source module
in this integration revision. The supplier path fixes one
`withReleasePolicy` paid base, its tagged live grid, one desk family,
and the actual chosen bids; the latter reads a paid node from a
matched record. The source files do not yet state a single theorem
identifying that record with every chosen live-grid desk. A build
cannot supply that missing semantic equation.

The narrow integration check uses one revision and six separate
module probes, with no local Lean invocation:

```text
ReaderSeededGridFamily2752
ReaderSeededOpening2752
ReaderLiveTagProjection2752
ReaderLiveSevenBids2752
ReaderLinkedLeafRecordSource2752
ReaderRetainedTipPrefix2752
```

For each module, require a successful VM compile and standard axiom
prints for its delivered theorems. Audit the source conclusions for
the same paid base, source, panels, selector and image before
marking `R.12.ASM.u4` closed. `installed_live_projection` is
conditional on a release policy, bids, and an initial desk; this
gate does not by itself prove that the final installed reader uses
that particular policy. Similarly `paidNodeAt_of_record` requires
its matching record premise. A direct consumer theorem must invoke
`paidNodeAt_of_record` with that premise before the linked-record path
can be marked assembled. These conditions must be supplied by
the final consumer or remain explicit.

## A physical consumer of the matched record

`Uniform2752.Reader.PaidCylinder.paid_covers_with_tip` already gives a
non-vacuous next step. From a launched physical paid entry, a tagged
leaf, a successful tree run, and a complete answer block it returns
`r,b` with `Cylinders.matchesBlock r v`; at the selected row it also
returns a concrete `PaidTerminalNode p l t c r b i value`. Applying
`paidNodeAt_of_record v` to that terminal node and matching block
gives `paidNodeAt p l t c v i.val = some value`. This uses the
physical source theorem and the linked-record theorem on the *same*
`r,b,v`, so it is stronger than merely importing their modules.

The exact Lean theorem, now written at
`ec855a9e368afcd258a84da36e7a46198135741e` in
`Uniform2752.Reader.PaidCylinder`, is:

```lean
theorem paidNodeAt_of_installed_tip {D : Finset Query} (hb : Bank.book ⊆ D)
    (p : Place) (l : Layer) (t : Tri (layerNumber l).val)
    (c : Fin (newCT (layerNumber l).succ.val))
    {x : Paid} {d w u o : MachineState} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y u o)
    (same : addr (rowIndex l).val x.p = addr (rowIndex l).val p)
    (carry : readTarget o = c.val) (tag : TaggedLeaf x.h l o t)
    (hit : (treeRun x.h u l).1.pc = successPC l)
    (v : PaidCell D p l → Ans) (all : fullBlock v x.h)
    (i : Fin (leaves (layerNumber l).val)) (row : row x.p l = i.val) :
    ∃ node, paidNodeAt p l t c v i.val = some node
```

Destruct `paid_covers_with_tip` to obtain `r,b,matchR,atTip`, then
destruct `atTip i row` to obtain its `PaidTerminalNode` witness and
apply `paidNodeAt_of_record v terminal matchR`. No choice of an
unrelated record is introduced. This theorem still does not identify
the node with `KeptHead.node_eq_of_result` or prove the final Reader
policy equality; those are later assembly obligations.

The retained-head bridge needs a specific shared starting state.
`paid_covers_with_tip` returns a prefix from the paid entry's state
`u` to its selected result `z`, with attached inputs and `Picked`
at `z`. `KeptHead.node_eq_of_result` accepts a prefix from
`r.lowerStart l` to that result and a `KeptHead r`, together with
its `Y`/`triples` data. An equality `u = r.lowerStart l`, or an
equivalent prefix transport on the same hash, is therefore needed
before applying the retained theorem. Equality of the result PC
alone does not align two runs from different starting states.

The probe branch at `f7c5a800b6a6ca0a5072bf9badc13b17298e115e`
diverged before the green base `309123b2b06c5275088acba98cb81a3dffbef1b3`.
An integration revision should contain the current green base and
the written supplier and consumer sources. A queue check on the
old branch can be used diagnostically but cannot certify the later
green integration revision.
