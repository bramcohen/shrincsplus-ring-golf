# The late charge without the physical invoice providers

The L supplier has to prove the same statement about Physical.lateSum.
It should not have to import the physical M1 proof to name that
quantity. The existing definition of Edge.late sums the small bills
on dates at least 32. It uses only smallBill, occurrenceCost and deepAt
from Alias29ContactsOccurrence and its imports.

Move the existing Edge.late declaration into
Uniform2754OutsideTripleEdgeLate with that single import. Keep
Physical.lateSum as the same expression Edge.late * 10^6, and put it
in that file under the original Physical namespace. EdgePrice imports
the definitions and leaves edgeSplit, checked and edgeBound exactly
where they were. LocalFourM1Core imports the new definitions and uses
the same lateSum on its physical interface.

The arithmetic of batched_late_le_cap is independent of the physical
invoice and of the late providers. It states that 1,199,570,944
divided by 2^20 is at most 1,144. Move this proof without changing the
statement into Uniform2752LateCap, importing the late definitions.
LocalFourHM1Caps re-exports it for its current clients.

The replacement L supplier can consume the charge and the final
arithmetic comparison through the new leaf. This does not prove the
bound on the charge. The direct, projected and incomplete parts have
their existing exact obligations, and replacing their proofs is a
separate task. The split changes no paid event, term or target.
