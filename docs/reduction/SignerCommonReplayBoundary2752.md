# Boundary for a common installed signer replay

A signer replacement can reuse the definition
of BootProof.topCall while dropping its old
proof producers. The definition is the
installed selfRunUntil at returnedPC, with
CYCLE_LIMIT and the existing tree entry.
The definition itself does not require
TopAgreement.returned or pricedReturn.

## Stop predicates and ordered calls

A checked fragment should give its actual
end state, step count and ordered list of
queries. Its live path should exclude, at
every proper state, the union of the stop
predicates needed by its consumers. The
final state may satisfy a stop predicate.

For a particular cut contained in that
union, induction on the same live path
gives Prefix and TracePrefix for the cut.
Use Prefix.ordinary and TracePrefix.ordinary
for ordinary steps, and their hash variants
for a query step. The latter record the
actual installed input and resulting hash
write at the same state. At the join of two
fragments compose with Prefix.trans and
TracePrefix.trans. The length is the sum,
and the query list is the concatenation in
execution order. The middle machine state
is shared by both proofs. Two independently
computed lists with equal cardinality are
insufficient.

For a return fragment ending at returnedPC,
the existing finish lemmas specialize this
prefix to CYCLE_LIMIT, given the reported
length fits in that limit. This identifies
the returned state and its complete query
list with the evaluation of BootProof.topCall.
A projection of the same live path supplies
the topCut path. The return proof can then
be reused on either hit or miss, with the
branch-specific register and memory facts
supplied by the common replay.

## Export the facts consumed by the three paths

The top-call consumer needs the return PC,
ordered calls on hit and miss, the x10 fact
for each branch and PackedTopBack on the
same state. On success it also needs the
actual continuation at the branch to the
seed call, with the one-query trace. The
PC change used in the continuation is
justified by the installed branch.

The owner consumer needs the successful
chosen pair, launch equality and the
bounded owner references. Reusing the
old TopAgreement.returned theorem would
bring back pricedReturn and jointHit.
The common replay must instead supply its
returned observation fields and boot
segment with the same recorded words.

For the stopped driver, Returned.initialB
currently supplies the exit link, the
initial ScanB realization and PaidProgressB.
The proof reads the boot frame, the bank
and pad conditions, the common query
history and the selected owner. These
facts are required at the exact installed
startup. A shared prefix to the return PC
alone cannot supply them. A replacement
stopped driver also needs the real terminal
case or a progress invariant that reaches it
within the installed budget, so the current
failure implication follows.

Keep the per-segment accounting fields for
the price consumer. A whole-path bound
cannot imply each phase bound. For example,
two segments of lengths 10 and 0 satisfy
a total bound of 10, but fail a limit of 5
on each segment. Retain the same phase
boundaries and label each length and call
list with its realized prefix. Similarly,
a common-root proof needs one shared hash
evaluation and the same marked and saved
words across consumers.

This specifies the proof boundary of the
three-consumer cut. The narrow return-only
replacement does not expose the counted
stopped-driver and physical-price code.
The recently reported R1 bounds are gross
source inventories, with the retained
MomentSharedConcrete path accounting for
much of their difference. No independent
credit is assigned here and no new limit,
machine instruction or numerical claim
is introduced.
