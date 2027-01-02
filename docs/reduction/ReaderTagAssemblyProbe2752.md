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

The written linked record source contains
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

The probe branch at `f7c5a800b6a6ca0a5072bf9badc13b17298e115e`
diverged before the green base `309123b2b06c5275088acba98cb81a3dffbef1b3`.
An integration revision should contain the current green base and
the written supplier and consumer sources. A queue check on the
old branch can be used diagnostically but cannot certify the later
green integration revision.
