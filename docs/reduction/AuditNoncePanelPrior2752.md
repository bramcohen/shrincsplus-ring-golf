# One priced issue service at the active sign

Conditional pass for the joint changes to NoncePanelPrior,
NonceSplice and NonceJoint at 82f9d3cd9. This supersedes the
returnInput and Source.prior portion of AuditNonceDirectRows.
The scope is the write argument of the direct RunGrid on the
same rows at which the panel is priced.

## Local sign step

In ReaderInstalledRunGrid2752.advance retain z, u, w, t, lt,
ag, act, sign and the indicated x from runMatch. The target is
w.Agree (t+1). Opening sign and applying act at that exact
node gives the output, successful sign equality and kept place.
In ReaderInstalledEvidence2752.Match.selected start at trialNext,
using that output equality. The rewrite by node, sign_step.mpr
and transitivity with out.symm have no selector dependence.
The three rewrites of service by x.grid.service and gridServiceP,
the reverse of B.hd and then x.row.layer are exactly the rewrites
in Match.panel.sign too. Thus at this node it suffices to show

    r.reply d h m = some z₀

for the actual output z₀. With selector none the left side is
the bind in issue. The two conclusions of supply rewrite the
outer opening to some and its continuation to some z₀. No
assumption on an arbitrary successful output at a different
node enters. No extension to an inactive first success is
justified by this step. In the selector-some case simply setting
opening to none and making the selected row pack to some value
already disproves an equality inferred only from an implication
about successful openings.

## Projections to retain

Use the accepted field of ReaderMaskPlan, fixed on this ordinary
member. In particular keep the argument d explicit if retaining
the notation r.digest d h after replacing d.active by r.accepted.
A Lean section variable d that is absent from the new definition
body and type will be dropped. One can instead remove it from
the digest calls consistently. The accepted version of Match.cells
ends by rewriting the word equality alone, without x.active.
In contrast x.active is still needed to transfer kept to the
actual cache guard. The old Match.install has the stronger live
premise and cannot simply be called here.

At runMatch keep the installed salt line and frame as in
Match.start and Match.panel. In the output proof retain one
terminal T and buffer. Following ReaderMaskPlan §§3–4, use
the same successful offer's salt at this T and its winning
digest word to identify the opening. In particular issuedKey
uses (w.h (Issued.SplitSalt.ask m r₀)).toFin where r₀ is the
salt of z₀. The ordinary digest reads h at msg r₀ m. The
message_eq and frame equalities are essential before rewriting
that second coordinate. The guard of the routed table uses
the active proof at w.place m z₀ carried to the picked place.
For pack use Matches.project on the same receipt and the
actual path and index checks of ReaderLookupSupport §11.
These are conditional uses of the payment, mask and catalog
lemmas. They do not construct any of those premises.

## Final row order

Pin, add extraRecorded and the normalized quarterExam disjunct,
then use scanInput. Preserve its pair and held clauses. Set
selector to none and use the routed catalog before constructing
both service and draw. SignedRow.menu only replaces point,
while Signing.menu installs the payload. Thus the compiled
menu proof of scanOptional is preserved and the priced service
is actually using issue. Keep the same issue definition at
every history including those with opening none. A rejected
or inactive lookup cannot release a signature by this route.

Apply poolReadout once for the final rows and use its b and u
throughout. Replace the advance argument of assembleGrid by
the local implication above with activeTop at the same scan.
No PriorEvidence or global selector is supplied. The previous
direct CacheEvidence and InactiveRanks arguments are unaffected
since their member fields are preserved. The receipt-specific
ShotTransfer argument at 09b42c692 remains available for the
separate selector-some route only. Do not use its conclusion
to identify the two payloads.
