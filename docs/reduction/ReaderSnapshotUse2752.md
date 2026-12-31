# Snapshot witnesses at the reader boundary

This is a source audit of the snapshotOfReturned row, 2.3.3,
and the shell comparison in W23 FoldPlan2752 at e4cb4f0e1.
The source pin is d6e732d357. The audit does not change the
interface or analyze what can be reconstructed from a new one.

ReaderPhysicalHit2752 returns one Snapshot together with
Snapshot.Realized and Snapshot.ForPaid. Realized includes
Chain.Header, History, and a paid witness with CallbackAt,
OwnerView, OrdinaryRows and retained opening evidence.
ForPaid ties the same snapshot to the particular Paid argument
by retaining its CallbackAt and OwnerView.

| Existing consumer | Snapshot evidence used in its proof |
|---|---|
| ReaderPhysicalCovered2752.covered | History, the paid witness, OwnerView.halfRecord and OrdinaryRows.logged. The ordinary front and retained high table justify SquareTable and the live links. selectedRank calls covered. |
| ReaderPhysicalChoice2752.pointerLive | The place equation and OwnerView.halfPointer. |
| ReaderPhysicalPaired2752.Snapshot.peerReturn | The paid witness, CallbackAt.run and OwnerView. It constructs ForPaid and invokes ForPaid.peer, which relates the paired callback to ModelRun and the returned flags, links and roots. |
| ReaderPhysicalReturn2752.Snapshot.returnRun | The paid witness, CallbackAt.run and OwnerView. It obtains the return run and reads the flags, links and half addresses. |
| Uniform2752NonceRealOperands.Snapshot.realOperands | The paid witness, OrdinaryRows.logged and the retained opening witness. It passes these to ofStored and signerRows to get the physical zero operands. |
| ReaderPhysicalTrial2752.shot_iff | Both Realized and ForPaid from snapshotOfReturned. Shot.success and Shot.trace consume ForPaid, and Shot.control uses Realized in the control transfer. |

These consumers already use more than History at this boundary.
A different interface would need to preserve or discharge the
listed uses in its new scope. The direct caller snapshotOfOffer
uses only Realized, while shot_iff uses both outputs. This
distinction follows from the two destructurings in
ReaderPhysicalHit2752.lean and ReaderPhysicalTrial2752.lean.
