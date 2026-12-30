# Capped issuance and the placed sign reply

## Approach

Use the statement in section 2 of LogBaseline2752.md on
bramcohen/w10-logbase and the actual paths in
[SignLogCapIssueLoop2752](SignLogCapIssueLoop2752.md).
Fix SignerLog.sub throughout, with the split salt wire, message
query, verifier predicate, fuel 2^25 and exactly 15 slots.
Quantify over a generated public key, retaining the same hash
function for generation, signing and verification. The statement
itself has no window, reachability or service assumptions.

## Estimate

Separating the statement from the machine proof permits the
reader to use it without importing the scan and retry simulations.
Each implication needs one or two path compositions, no new
numerical checks and no traversal of the fuel or image. The
physical prerequisites are substantial. In particular the image
at the baseline bec792c601 has a limit of 26 at 0x1454 and no
limit helper call at 0x11d8. Keep the installed-window obligation
explicit in the retry producer. No theorem about the 26-slot
loop is substituted for the capped one.

## Math for the proof

Given the generated key, choose one relation on trees and
marks and use that same relation in Boot and Paid. Apply
Boot.path to reach ready at the full counters or reject.
Apply signing to this path and Paid. Its loop performs the
absolute index conversion only under the live bounds.
A second sufficient condition for Paid is a return witness
for every reached paying entry, using the same scan, request,
reply and selected place. Apply paid_paths with the installed
windows. The caller can choose the relation separately for
each key, message and answer function.

For a successful sign, projecting output from machinePrograms
commutes with evaluation by the map rule. Apply Signing.parsed
at exactly this buffer. Verification follows by Verify.accepts
with the supplied verification cycle bound. For the service
application keep the concrete output buffer in scope. A physical
supplier given success and its parse must still produce the
winning visit, the actual pack writers and equality of the
service payload. The parse alone does not determine the writer.
Apply the placed last-writer implication to this supplier at
the same key and oracle, after recovering the parse from the
issuance statement. No inversion of verifier acceptance is used.
