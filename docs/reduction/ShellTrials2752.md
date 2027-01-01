# What the four reduction interfaces can retire

Use the planned graph in [RoleComparison](RoleComparison2752.md).
None of the four changes alters a distribution, fee or inequality.
All have zero μG cost conditional on the same physical premises.

## Population and physical reader

Keep the population theorem of ReaderResidual2752 and the placement
theorem of ReaderGridPPop2752. Their use in ReaderPopulation2752
constructs exactly the count, source and path of GridBounds. Export
the existing grid_path inequality

```lean
castQ (gridMean X) ≤ common F T Q z hu + castQ (debit (Q-6) (lostMass F T))
```

Apply grid_normalize to count and path and use monotonicity of addition
with source. The hypotheses counting unusable draws and bounding the
source remain necessary. Use grid_top with the actual transfer for the
final bound. The physicalReader definitions merely choose an active
default by active_exists and specialize preparedReader to the induced
slots. Keep preparedReader and active_exists. At each eventual call,
choose the same default and supply those slots, the paid proof, bounds
and transfer there. Neither wrapper has a named caller in the pinned
hand sources. Do not charge the entire physical or log assembly file.

The two colliding population declarations are alternative routes.
[BlockReview](BlockReview2752.md) already identified this duplication.
The frozen S inventory does not charge it. The later full plan explicitly
charges both ReaderPopulationGates2752 and Uniform2752ReaderPopulationPath.
The latter has only the former as an import user. Omit both only in
the full plan and keep all block hypotheses.

## Replica transport

The trial premise that reassemble exports a full replica identity is
incorrect. It already exports a scalar identity for arbitrary f. The
two clients apply it to exactly the same masked observable. Keep
Services.masked and Services.normalized in Actual. In Normalized keep
sliceGood as the original filter so its clients can still unfold it.
Remove maskRaw and physicalMean. In Services.physical after unfolding
accepted and rows, apply normalized with the same arguments used for
physicalMean. The target is definitionally identical because sliceOf
and sliceGood are the same filter. The stability, coupling and nonempty
proofs remain unchanged. No cancellation on an empty selected slice
is needed. Only the ambient set is assumed nonempty.

## Returned snapshot

Keep the current interface

```lean
theorem snapshotOfReturned {x : Paid} {v t : MachineState}
    (receipt : ReturnedOffer x v t) :
    ∃ r : Snapshot x.p, r.Realized x.sk x.h ∧ r.ForPaid x
```

It already carries one snapshot. The existential paid trial inside
Realized is insufficient to select x. With two abstract trials A and B,
identical key, hash and place, and only A satisfying the callback, the
existential holds but the callback for B fails. This refutes the logical
projection from matching fields alone. It does not assert both trials
can occur in this machine. Shot.success extracts the receipt for x,
and Shot.trace uses its peer, so retain ForPaid. The Offered consumer
uses snapshotOfOffer to forget that field. Charge zero saving.

## Reached cap

Keep the local simulation and the reached split in CapReached.priced.
The unreachable case uses failed_local, hence dropping reach without
that proof would strengthen the obligation. Expose only

```lean
def PhysicalRows.input (work : PhysicalRows sk m mark cover) :
    CapRowInput (initialState sub .sign (sk,m)) mark (visit sk m) (S sk m) (markedLost sk mark)
      (LogRows.C (initialState sub .sign (sk,m)) D) (LogRows.R D)
```

Inline the fields of cap_input here. In first apply CapReached.pass to
the function taking reach to the local_order of the row supplied by
work at the same arguments and reach. Use the same logReplay proof as
before. This is beta reduction of PhysicalRows.search and cap_input.
It retires the duplicated CapSearch quantification, leaving packet_mem,
CapLocal, CapReached and all bounds intact. Both the snapshot provider
and cap modules are billed to machine correctness in this allocation.

## Measurement on the hand sources

| Interface | Smaller boundary | Raw B saved | Full-plan interpretation | μG |
|---|---|---:|---|---:|
| Population and both physical readers | grid_path and preparedReader | 22,984 + 4,632 | 20,756 planned B for two complete files, wrapper savings unpriced | 0 |
| reassemble | normalized on the same filter | 1,338 | Part of Normalized, already discounted | 0 |
| snapshotOfReturned | Keep one snapshot with both proofs | 0 | Machine provider unchanged | 0 |
| CapReached | PhysicalRows.input | 983 | Program correctness, outside shell | 0 |

The first two rows give **28,954 raw B** in the shell. Of these, 22,984
come from whole files priced at 13,063 and 7,693 B in the full ledger.
The remainder is a raw trial only. The last change drops 1,447 B in
Active and adds 464 in Physical. Allow for restoring caller arguments
if required. None of these reductions is booked against FullRoute.
The 445 kB sensitivity in RoleComparison is unsupported by these four
trials. In particular one cannot remove all 64,270 planned B of
SignLogCapNondraw just by hiding the intermediate reached predicate.

Run `python3 -I -B docs/reduction/scripts/ShellTrials2752.py DIR/hand-src`
with the RoleComparison snapshot. Optionally pass a fresh directory for
the five proposed replacements. Two other modules are omitted. The
ten-line report has SHA256
`869fefc78bee3c4d0e02aa0408dfe72c5dd62c79732e55967d2dc5da216eba8b`.
The sorted module name, NUL, replacement text, NUL records including
empty omissions have SHA256
`cfb11a8a82e12b882b83ca283f03bbc5bc4ad355d2449eaf8975ed63c4476901`.
This measures source transformations before kernel checks, graph pruning
and packing. The program files require the archived graph.
