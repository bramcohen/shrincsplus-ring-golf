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

## Using the issue statement before proving physical paths

At the current sign state include the current grant in the
visible reply. Let R be the optional service signature. For
the actual successful machine output z, supply the following
writer obligation for every b. If z parses to b and b satisfies
the verifier predicate on the exact framed digest of z, then
R bound through wire.parse is some b. This asks for equality
of both the salt and the remaining payload. Merely exhibiting
an accepted body would not suffice.

Issuance supplies such a b by the parsed-buffer result. R
cannot be absent. If it contains y, raw_exact gives both
wire.pack b = y and wire.pack b = z. Hence y = z. Now the
sign-step equivalence proves equality of the two successor
states. Destructure the actual sign in the placed implication,
keeping its guards and current grant. Conversely the existing
physical writer evidence yields the required parsed reply:
the service reply is the pack of its signature and the machine
output is the very same pack by the final writer, encoding
and profile lemmas. Rewrite the given parse along this equality.
These proofs use one option split and two applications of
raw_exact, independently of the 22,016-bit buffer width.
