# Project the issued ticket using current retained reads

W21.133 follows NoncePanelPrior and NonceHeadAssembly on 9281cf0b9,
using the current Receipt.At as directed. The older Matches.project
used in ReaderLookupSupport at 3d27100b0 is absent. Following imports
from 36b31c4b1 until a module present at f753c51ef, the missing
Pieces closure contains 31 files and 133824 B. Catalog would take
45 files and 225155 B. Neither closure is restored.

Fix a table before the service, a ticket q and l.At s w m q z.
Assume tab q = some row, row.Sources q (profileIndex l.r.a)
l.r.reads l.r.o and equality of each saved slot. Rewrite the bind
at that entry. TicketRow.Sources.result applied to these saved
slots and the actual At.bytes proves row.pack q = some z since
the payload is the render of these reads. The table need not have
any other successful entry.

For a representative r.At s v n q y use that same projection on r.
Use l.At.shared with the representative and the indexed Comparisons
of e55f16c73 to get Fields and hence sameOutput. Transport some y
back to some z. For q = issuedKey w m z this gives the second
conjunct of IssuedService. The reached output, guard, successful
lookup, representative comparisons and provenance of its retained
fields still have to be supplied by the physical construction.
No salt selector or consistency assumption for unrelated trials
is used.

## Explicit read projection

Use Receipt.Matches l row q with the profile equality,
(row.reads q).Agree l.r.reads and sibling equality. Apply
Agree.packed to At.bytes after rewriting the profile. Sources
and the saved slot equalities above give the same comparison.
For the issued specialization construct Agree field by field.
The salt field reduces to q.1.val equalling the salt read from
the retained entry. Rewrite l.x.salt_eq and At.salt as in
Receipt.Shared.reads. All other field and sibling comparisons
remain explicit. Keep the table hit at this issued key.
