# Active sign writer audit

SelectedWriter2752 at fc7e4a088 passes conditional on the stated
PriorEvidence and OnDraw at the same runTrial. Fix that trial and
an active sign at index i of the usable column. The size equality
gives the strict bound required by SignedRow.advance. Apply
scope_writer as checked in NonceScopeAudit2752, retaining both its
trial agreement and the forward direction from grid Diff to trial
Diff. Expanding successor agreement by the two walk recurrences
and rewriting the real state by current agreement gives equality
of follow and the machine step. This implies exclusion of trial
Diff by application of inequality to that equality. Classical
double negation is needed only for the reverse implication.
Hence advance suffices. This argument does not transfer Active
by changing its hash.

For returnRows, Source.install always puts some in the selector,
even when there are no outputs. Its salt and row projections are
therefore governed by Source.prior, which uses the same return
relation for Salts, BytesAgree and packability. The resulting
PriorNode enters Match.selected by the some branch of Match.prior.
The construction with selector none and OnIssued in
ReaderLookupSupport2752 §8 at d6d156d55 has a different producer.
One cannot supply the none premise of Match.panel for returnRows.
Both constructions still need their own installed prior proofs
when the member table is transported.
