# Query locations for the 2,752 failure-log stages

## Approach

Use the guarded signer in SignLogTarget2752 with the common set and row sets
of SignLogRowRegions2752. The consumer keeps all key-generation queries
fixed. Prove the conversion on a single query, before inspecting any tape.

## Estimate

The inclusion is deterministic for each of the four ranks. The only two
cases are a key query and a non-key query. There is no probability loss.

## Proof

Take the same witness of membership in the finite query domain. A key
query lies in the new common set regardless of its old address. Otherwise
an old common query stays common and a row query keeps its rank and
address, with the additional non-key condition. Thus each union of the
common set and one row maps into the corresponding new union.

Induct on the oracle computation. A pure return gives an empty list.
For a query, the head is allowed by the first conjunct of Within and
the tail follows by induction on the continuation at the tape's answer.
Apply this to each guarded tree after leaf selection and to the owner
with any incoming target. Widen the two lower tree bounds by the upper
rows required by Locations. Composition, flags and carries do not depend
on the partition. This establishes replay under Covers, leaving the
first-pass hypotheses and physical execution correspondence separate.

## Lean

SignLogStageLocations2752 provides logFlags, logLocations, logReplay and
owner_log_calls in Alias29.U2752.SignerLog.Scan.TargetStages.
