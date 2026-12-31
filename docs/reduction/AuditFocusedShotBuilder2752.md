# Audit of the focused shot and shared builder comparison

## NonceFocusedShot2752 at c7f143852

Conditional pass with a witness clarification. Source.ShotTransfer
is needed for the direct source of a fixed member. This order
matters for Scheduled. In each Fits use the supplied signing and
gate. Its menu still has the packet projection of MenuSource.build
since Signing.menu only changes payload. The undoPlaced and
upperRead proof of AuditReaderScheduled2752 thus works for these
arbitrary Fits without indexAt. Use pin on the common input as
in NonceDirect2752 before scanInput. The recorded proof survives
the extraRecorded disjunction and the fixed proof survives the
two additions of held reads and root cells. Both proofs survive
the later signing update.

In the universal target at Receipt.At fix p from v's output.
Use its place, hash and sk equations and l.reached. For the
physical reading strengthen the construction of snapshotOfReturned
at l.offer. In the namespace of ReaderPhysicalHit2752, after
importing the definitions of ReaderPhysicalReturn2752, take

~~~lean
theorem snapshotAtReceipt {x : Paid} {v t : MachineState}
    (receipt : ReturnedOffer x v t) :
    ∃ r : Snapshot x.p, r.Realized x.sk x.h ∧ r.ForPaid x ∧ r.Returns t
~~~

Use the **proof body** of snapshotOfReturned through the
construction of r. Before closing the existential, retain
run : Reached x a i t from receipt.pairedHit. The existing
keep and view give r.Returns i exactly as in Snapshot.returnRun:
take keep.flags at (r.owner o,j), keep.links at the indicated
halfSlot and keep.halfAt view (r.owner o) u. No place transport
is needed at x.p. Rewrite this entire proof by run.exactReturn
to get r.Returns t. Conjoin it with the previous two proofs.
In particular do not extract the return from keep.run after
packaging. ForPaid fixes x but the type of CallbackAt.run
binds its own existential terminal state.

At l.x.p take (l.x.sk,l.x.h,r) with the three reflexive
equations and these Realized and ForPaid proofs, then transport
to p along the place equation. Keep Returns l.i separately.
For the right conclusion shot_iff suffices without strengthening.

The retained payment is X = l.x, independent of the quantified
first trial x. Use the cut u₀ inside the opening of l.offer.
The initial ReachLeft is its physical pre-seek prefix. Retain
the entire successful run for comparing endpoints. Now the
support for preview belongs to this actual paid success by
Returns l.i regardless of the decomposition of the front.
Use the same strengthened construction when projecting a
reached physical success into the validation proof.

At the same p, v's kept and Fits identify ordinary activity.
The physical successful observation at v validates by the
positive-exit proof. Transfer through the ordinary observation
to the second installation w on all its dependency words.
This uses the same ordinary higher input. No path at w and
no equality between the ordinary and w output places is needed.
The two deep arrays agree through U S H as in actualZeros
before projection, separately for each key. For the right
FirstTrial Y, localZeros at w.sk applies since LocalReads
supplies the non-message word test for firstHash_off. A ring
query also has low byte 231, hence unpackWord at zero differs
from 3. So the whole w vector at p survives firstHash. For
the public words use the two DirectGate.read equalities and
the low-byte tests 0 and 4. The two-key comparison nowhere
requires v.sk = w.sk.

Use Y.bank for its launch, eligibleCut for Y's cut and the
common carry, and the full physical-to-model comparison for
the right typed endpoint. The synthetic comparison by itself
only gives a status. The right model bound adds 1 + 33688579
to n + 84845 ≤ CYCLE_LIMIT − 33688580. This gives ModelRun
with exactly the required packing reserve. The implication
remains conditional on the upper and mixed traversal lemmas,
installation laws and projected observation comparison.

## SharedBuilder2752 at 2a8b61cdd

Pass for Shared.reindex. The actual Shared third field is
independent of the state. Copy it from the **destination**
Shared witness. For example the forward transformation at w
from J to I is

    ⟨h.1.trans E.symm,
      fun f hf k hk => (h.2.1 f hf k hk).trans (C f hf k hk).symm,
      left.2.2⟩

where E and C are oriented from I to J. The reverse uses E
and C forwards and right.2.2. In SignLogHeapWitness2752
Inputs.triple has two unrestricted natural arguments. The
column-nine example works because the cell test stops at
eight and each of 2,5,8 differs from nine. Thus even the
high-word condition holds on the modified array.

Builder.tree has the required orientation from output memory
to the input register. For the right before success use the
req projections at Entry, as in NonceUpperAcross, rather than
requesting a successful StageReturn to invoke builderInputs.
The valid-domain equations then suffice for each model. For
column comparisons distinguish the gate's placed table from
its completed hash. For a prescribed decoded cell on the
completed hash use Keeps with the exclusion from the free
set, as in upperRead. Reading the placed table alone only
needs its TableWord. Neither gives equality on a free cell.
This verifies the reindexing and its interface, conditional on
the matched builder inputs and the common template.
