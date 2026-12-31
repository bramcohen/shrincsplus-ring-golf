# Specialize the physical writer at the active step

The target is the lastWriter binder of gridBounds_of_place_pop in
[ReaderPopulation2752](../../src/ReaderPopulation2752.lean) after
identifying a single grid visit with its capped trial. Names below
use the opens of ReaderInstalledWriter2752, ReaderInstalledOutput2752
and R9aPaymentReply2752 at `bramcohen/astra-w21-measure` `a7220268a`.
The two hypotheses concerning the actual installed panel remain
separate census steps. There is no claim here that a catalog exists.

## Statement

```lean
theorem activeWriter (w : Trial Empty) (b : PanelData w)
    (rows : TicketRow.Table) (base : Panel size Empty)
    (panel : b.panel = TicketRow.panel rows base)
    (i : ℕ)
    (sign : IsSign w.p w.tree w.x i) (active : w.Active i)
    (installed : ∀ m k es rel, Run w.p w.tree w.x i = ((Raw.sign m k,es),rel) →
      ∃ pair tree, w.InstalledAt b m pair tree)
    (visits : ∀ m k es rel, Run w.p w.tree w.x i = ((Raw.sign m k,es),rel) →
      OutputRows w rows m) :
    ¬ Diff programs w.sk w.h w.p w.tree w.x (Run w.p w.tree w.x i)
```

## Argument

Eliminate sign to get m, k, es, rel and the node equality e. Apply
active to exactly these witnesses and e. By Trial.Active in
ReaderWriterLaunch2752 this gives z, a successful evaluation out at
w.sk and m, and kept at w.place m z. Use installed at the same node
to obtain pair, tree and d. Apply fieldsOfOutput to b, es, m, rel,
rows, base, panel, d, the visit at e, out and kept. The result is
FieldsAtReturn for d.plan. Trial.preparedB applied to d and this result
supplies PreparedB. In the goal rewrite the run using e and apply
sign_step in the direction used by Trial.lastWriterB. The equality
of answers is the transitive composition of Trial.replyB at
physicalBootGoal, this preparation, out and kept with the symmetry of
out. Agreement is available when constructing installed
and visits. The local implication itself does not use it.

In the grid application fix a usable exterior and key pair, Keep, the
two event exclusions, the index bound and agreement before constructing
installed and visits. The supplied rows and panel identity must refer
to that visit's service. One way to discharge visits is outputOfCatalog
in ReaderInstalledCatalog2752, with the same pair, kept predicate,
genuine labels and placed catalog as in the panel identity.

## Quantifier check

Deriving InputsB by invoking fieldsOfOutput at every sign node would
also require a successful kept output at every such node. A sign node
with a successful but unkept output has IsSign and fails Active.
For example take a singleton output space with the retention predicate
constantly false. The local implication uses Active only at the step
selected by lastWriter, exactly where that premise is supplied.
