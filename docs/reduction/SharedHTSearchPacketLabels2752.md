# Separate common builder requests from labelled HT search requests

A paid HT report tape is the list of the physical builder, followed by
empty seek setup, followed by the deterministic search and physical
judge offers. Its builder and search parts have different observation
properties.

For the builder, `LowerLeaf.installedQueries` gives `permitted a q`
for an arbitrary address `a`, on the same actual prefix. Apply it
twice at two distinct addresses to the builder prefix itself.
A row label `some b` would imply equality of the two distinct
addresses. Thus the builder request is common, since its non-message
tag is already a permission field. This argument does not classify
the builder queries as unread or assume independence for them.

For each physical deterministic search phase, keep the positive row
equation in the packet decoding proof that supplies its existing
permission. The `top_permitted`, `suffix_permitted` and
`branch_permitted` proofs first derive `row2752 q = some (addr l p)`
from the encoded layer and tree words. Expose that equation separately.
At a physical tip, `TipAt` is needed to select the leaf form of its
header. The first request has kind 1; HT1 and HT2 also have the
second request with kind 9. At a physical matched join the request has
kind 2. Those three packet kinds decode to the same row address.
A logical configuration with a tip phase and an interior active
index would give kind 2 to the first header and kind 10 after the
second-tip tag adds 2048. The leaf witness excludes that artificial
case. The other search phases contribute no queries.

In the native tagged-prefix recursion, concatenate the positive
equations from the current physical phase and the successor. The
existing first-stop uniqueness supplies the same deterministic trail
for both sides of the matched search. The judge callback has its own
positive row equation: `offer_addr` decodes the proved two address
words from `Entry.callbackDigit` and `Entry.callbackUpper`.
Preserved address words transport that proof to every offer after a
resume. Append these callback equations and the deterministic phase
equations through the physical finite finish run, preserving order
and repeated requests.

The installed report tape then splits into common builder requests
and exact current-row requests. For the latter, the proved shared
observation footprint gives unreadness outside the row's own tape.
One-block charging for the physical phases is a separate existing
packet property. Within-row repetitions still require the ordinal
replay argument, and the tree-site or offer-rank projection must
identify which fresh occurrences enter the coupled arrays.
