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

There is a direct supplier composition available. The proof of
`installed_live_projection` invokes `installed_seven_grid` and gets
one desk family `p` together with both `deskMatchesGrid` and
`sevenGridTest`, then keeps only the result of `live_projection`.
`ReaderLiveSevenBids2752.exact_seven_result` accepts those *same*
two proofs for the *same* `p`; `exact_seven_bids` gives the actual bid
at every key. Therefore the following installed theorem is valid
under the existing `hQ`, release policy, input bids, and initial desk
premises, with `base := withReleasePolicy a Q input d policy`:

```text
∃ p,
  (∀ b, (p b).bid = inputBids b) ∧
  deskMatchesGrid a Q input b₀ p base f menu point complete ∧
  (∀ k : (seededTags a Q input).B × ReaderLeaf.DeskKey,
    actualBids (exactSevenProjection a Q input b₀ p base f menu point complete) k =
      liveSevenBid a Q input b₀ p base f menu point complete k) ∧
  liveProjectionResult a Q input b₀ p base f menu point complete.
```

Destruct `installed_seven_grid` once to obtain
`p,preservesInputBids,matched,test`.
For the bid field use `(exact_seven_bids ... k).1`; for the last
field use `exact_seven_result ... matched test`. This closes the
installed *supplier* composition without changing the selected desk
or postulating a second grid. It still does not prove that the final
Reader release policy is this `policy`, nor identify a linked physical
record with a retained answer; those remain downstream obligations.

There is also a bid-field gap. `installed_seven_grid` preserves
`(p b).bid = inputBids b` for its arbitrary input `inputBids`, while
`exact_seven_bids` concerns `actualBids exactSevenProjection`, whose
row-seven bids are constructed from `p` and the selected targets.
The theorem above deliberately states these as two different bid
objects. Taking an input bid function whose rate is zero while the
constructed `liveSevenBid` has rate seven shows that one cannot infer
`(p b).bid = actualBids exactSevenProjection b` from these results.
A final installed Reader that reads `p.bid` needs an additional
choice or equality theorem tying that field to the exact projection;
merely sharing `p` does not supply it.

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
`paid_covers_with_tip` returns **two** prefixes to its selected
result `z`: one from the paid entry's incoming state `u`, and one
from its post-entry state `o`. `KeptHead.node_eq_of_result` accepts
a prefix from `r.lowerStart l` to that result and a `KeptHead r`,
together with its `Y`/`triples` data. The useful equality is
`o = r.lowerStart l`, or a transport of that second prefix. At the
lower layers `u` is the previous layer's terminal state, so
`u = r.lowerStart l` is generally false. Equality of the result PC
alone does not align two runs from different starting states.

## Conditional paid-node / retained-answer identity

The next statement can be proved without choosing a second cylinder
record. Fix the same paid execution `x`, launch and `Entry`, and a
`Retained x d w z s i` with `KeptHead r`. Fix a layer `l`, paid tag
`t`, copy `c`, a complete block `v`, selected leaf index `q`, and
the `Y` and `r.triples Y` used by the retained answer. Assume the
premises of `paid_covers_with_tip` and additionally

```text
o = r.lowerStart l,
row x.p l = q.val.
```

Then the exact conclusion is

```text
paidNodeAt x.p l t c v q.val =
  some (LeafAnswer.node (wireIndex l)
    (evalWithAnswerFn x.h
      (tipPacket r.a r.wire (wireIndex l) (Y (wireIndex l))).run)).
```

Use `paid_covers_with_tip` with `p = x.p` to obtain one matched
record `r0,b`, the selected result state `z0`, `pairs`, and its
`PaidTerminalNode` witness. Its `kEntry` prefix starts at `o`, so
rewrite by the displayed equality to obtain a prefix from
`r.lowerStart l`.
The returned `Attached.Inputs`, result PC, success register and
`Picked` discharge the corresponding hypotheses of
`KeptHead.node_eq_of_result`. That theorem says the retained
`LeafAnswer.node` equals the 129-bit `HT3.value` read at
`Lower.chosen (lower l) (row x.p l) 0 pairs` in `z0`. The row equality
makes this the same pointer as the terminal witness, which uses
`q.val`. Finally `paidNodeAt_of_record v terminal matchR` turns the
*same* matched record into the `paidNodeAt` equality. Rewriting the
node value with the retained identity proves the conclusion.

The added equality of starting states is a real proof obligation,
not a consequence of equal PC or the complete block. The retained
start is `r.pr.call2`, `r.pr.call1`, or `r.pr.call0` by layer. The
`Entry` post-state `o` is constructed from the corresponding
`incoming`/`nextReady` stage, and `Front.keptHead` constructs its
`Prior` from the same `nextReady` witness. A shared construction
should identify `o` with the appropriate call state; separate
arbitrary `Entry` and `KeptHead` premises do not. At `.ht2`, both
the incoming state and post-state are `w`; at `.ht1` and `.ht0`, the
incoming `u` is the preceding layer's selected state and the
post-state `o` is the following call state. Until the shared-path
equality is supplied,
the statement is conditional and does not close the final Reader
policy. The conditional identity does, however, connect the physical
matched record and the retained answer at the selected leaf, which
the current import-only path does not establish.

The equality can be supplied by a **joint construction** from the
one `nextReady x d w .ht0 y u` witness used by `Front.keptHead`.
`Front.headPrior` destructs that witness into the three handed
stages, constructs a `PathWire.Prior` with call states
`(w, s₁, s₀)`, and `Front.keptHead` moves this prior through later
owner spans. `PathWire.Prior.move` retains `call2`, `call1`, and
`call0` definitionally. On the entry side,
`Entry.entryOfIncoming` destructs the corresponding `incoming`
stage. The case table is:

| Layer | Post-entry `o` | Retained `lowerStart` |
| --- | --- | --- |
| `.ht2` | `w` | `r.pr.call2 = w` |
| `.ht1` | the `.ht2` handed stage's following state `s₁` | `r.pr.call1 = s₁` |
| `.ht0` | the `.ht1` handed stage's following state `s₀` | `r.pr.call0 = s₀` |

Construct the entries and retained prior after destructing the
shared witness once, then close each row by the displayed definitions
and `Prior.move`. If one separately existentially chooses an Entry
and a retained prior from unrelated `nextReady` proofs, this table
does not identify their witness states without a uniqueness theorem.
The joint construction is the correct installed supplier interface.

The probe branch at `f7c5a800b6a6ca0a5072bf9badc13b17298e115e`
diverged before the former green base `309123b2b06c5275088acba98cb81a3dffbef1b3`.
The Reader integration branch merged the new green base
`90500873eea4f47685d113e02d703c30bc468c7b` at
`85c73e79442581c18a6161fc05480ff3b604337b`. A queue check on
an earlier source SHA is useful for diagnostics, but the final audit
requires the theorem on a green-based integration revision.
