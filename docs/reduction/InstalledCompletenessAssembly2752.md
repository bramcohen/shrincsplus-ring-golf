# Capped completeness assembly

The checklist points CERT.2.ASM at images2752_complete_rows, an
assembly for the earlier HasRows and ActualCover obligations. The
[crosswalk](SignLogCompletenessRisks2752.md) identifies the capped route
already connected to the certificate. Give it a distinct name in
SignLogCompleteRows2752.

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

At 752b4c1cab SignLogOwnerPhysicalRows2752 imports the capped
assembly and does not reach SignLogCompleteRows2752. Import it to
use the existing proof objects directly. The certified value and costs
are unchanged. The named wrapper still requires a VM build and audit.
