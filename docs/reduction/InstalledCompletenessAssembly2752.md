# Capped completeness assembly

The checklist points CERT.2.ASM at images2752_complete_rows, an
assembly for the earlier HasRows and ActualCover obligations. The
[crosswalk](SignLogCompletenessRisks2752.md) identifies the capped route
already connected to the certificate. Give it a distinct name in
SignLogOwnerComplete2752.

~~~lean
theorem Alias29.U2752.images2752_complete_capped :
    Alias29.U2752.images2752.Completeness
~~~

The theorem takes no parameters. Apply completeOfCappedRows to the
installed Statement from SignLogS11Installed2752, with fuel 2^25 and
15 paid slots, and to the rows produced by InstalledRows.rows_of_returned.
Give the latter the returned result of LogCap.BootProof.topAgreement at
each successful root and InstalledRows.physicalOwners at each key and
message. This is the proof assembled by installedCompleteOfPhysicalOwners
and used by SignLogCompleteAssembly2752.

completeOfCappedRows supplies the keygen tie, lost domain, draws, miss
implication and verifier from the existing producers identified in
InstalledCompletenessLeaves2752 at 9b9532ca7. The tail uses
CapStageModel, HasCappedRows and CapActualCover, supplied by
installedStages, the returned owner rows and installedActualCover.
CERT.2.4 and CERT.2.5 concern the earlier HasRows and ActualCover
statements. No old row or cover premise enters this proof.

The new theorem names installedCompleteOfPhysicalOwners. The
certificate invokes the new declaration. SignLogIndexedRoot2752
requires the startup, common, Started and visit definitions in the
SignLogKeyTail2752 closure. Its proofs use gaveUpCap and do not use
the fixed-loop cover. Changing that import removes SignLogMarkTail2752
from the certificate and capped owner proof closures at 752b4c1cab.
The legacy wrapper remains in SignLogCompleteRows2752. The certified
value and costs are unchanged. VM build and audit are pending.
