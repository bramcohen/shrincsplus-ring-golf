# CERT.3.2.6.C — concrete lower stop times in the transcript fibers

Use the bounded lowerStageStopTime at each of the
three HT boundaries on the live fiber. The record can
give formulas for these times: from the scan checkpoint
use layer 2, from that common HT2 endpoint use layer 1,
and from the HT1 endpoint use layer 0. These formulas
replace separate assumptions of pathwise stop-time
equality. They are definitional when these bounded
times are chosen as the boundaries.

At the endpoint of any one of the three reference
fibers, replay all states and ordered read histories
through that endpoint as before. Replay of the live
cut yields the common seed reply and scan coordinate.
The latter coordinate occurs by the scan time, which
is at most the reference fiber endpoint. Signer-prefix
coverage and agreement therefore give equality of that
scan reply on the two hashes. Both runs retain the
common tree and mark from the key cylinder.

First identify the scan time from the common live
cut. To compare a lower stop, use its formula on both
tables and substitute the already common preceding
time. Apply lower_stage_stop_eq_of_prefix, restricting
the replay to the reference stop. Both equalities of
hash replies are already available from the reference
transcript. Iterating this step gives the earlier and
current lower times used by that fiber. The resulting
cylinder proof can also use the recovered scan reply
directly in its physical-kind comparison.

The fresh slice before the scan still needs only the
scan-coordinate equality from cut replay. That slice
inserts its given reply at this coordinate. It must
not require agreement with the reference scan reply
before inserting the fresh one. The owner time and
the success, failure, and cursor witnesses are separate
from these three lower stop identities.
