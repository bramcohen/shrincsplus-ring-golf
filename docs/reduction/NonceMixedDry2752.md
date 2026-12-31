# Trace of the cold setup and hit branches

Specialize NonceExitCalls2752 and AuditReaderNormalized2752
to the shared QuarterPath and HalfPath library. In the signatures
of QuarterPath.quiet, turn and arm and HalfPath.beginRun replace

~~~lean
good q ownerStop (.leaf p) s t n
~~~

by

~~~lean
Chain.Listed p q s t n []
~~~

The old proof of quiet already constructs the empty trace via
drySteps. The other proofs pass it through at lengths 11, 15
and 9 respectively. In particular on a quarter hit just the turn
has run and no new chain query exists. For HalfPath.call with u
the actual arm state retain

~~~lean
Chain.Listed p q s t 254 (Chain.requests q u hdr (parent o i) 0)
~~~

The 11-step preparation is quiet. Compose its empty list with
the 243-step runListed at u. The new list reduces by empty
append. Project by Listed.goodPath for unchanged clients.
The cold quarter uses runListed at its actual arm analogously.
Its 15-step arm is separate and has the displayed empty trace.
