# A single issued catalog at each Reader tag

This is the catalog construction of ReaderActiveMask2752
(PR #677, 02b3bc8520182501e294882a572a5faf263e9198).
It uses the cross-member byte conclusion of ReaderReceiptBytes2752
(PR #676) as an explicit premise. The acceptance predicate can be
chosen independently, including the installed mask of PR #678.

## Definitions and statements

Use SignedRow with the same variables and MemberTab instance as
Uniform2752NoncePrefixIssued. Let F₀ := offerInputs input f,
d₀ := orderedData d F₀, and s(t) := issuedSource d₀ hb Q t.
Let tag : Member F T a D R → B and A : B → P → Prop.

Define `SharedKeyBytes` to require that whenever tag t = tag u,
s(t).Reached D w m z and s(u).Reached D v n y, and
issuedKey w m z = issuedKey v n y, then z = y.

At b and q define the proposition

    TaggedIssue b q :=
      ∃ t w m z, tag t = b ∧ s(t).Reached D w m z ∧ issuedKey w m z = q.

Choose one member t from this proposition if it holds and put

    sharedCatalog b q := (s(t).reachedTableBy D paidReceipt) q.

When it fails use none. Since the choice depends just on b,q,
different users of the shared table make the same lookup.

Define the new data

    sharedData := { d₀ with
      catalog := fun t => sharedCatalog (tag t)
      accepted := fun t => A (tag t) }

The new issuedSource at t is definitionally s(t); the actual signing
rows and accepted field of directRows sharedData are respectively
sharedCatalog (tag t) and A (tag t).

For every s(t).Reached D w m z and q := issuedKey w m z, under
SharedKeyBytes the shared result is

    (sharedCatalog (tag t) q).bind (fun row => row.pack q) = some z.

## Proof

Use the given reach to witness TaggedIssue (tag t) q. Unfold just
the dependent if and take its chosen member u. The choice spec gives
tag equality and some reached v,n,y with its issued key equal to q.
Specialize reachedStart_offer to u and apply orderedCatalog there to
that reached witness. Its pack projection gives the bind equation
for the member table at issuedKey v n y. The equality of this key to
q rewrites both the accessed coordinate and the argument to pack.
SharedKeyBytes then rewrites the returned y to z. This proof keeps
the selected row entirely within the existing receipt table.

The field equations follow from directSource and the definition of
issuedSource, whose menu and other fields do not inspect either
catalog or accepted. This is the same reduction used by
issuedSource_unchangedBy and winnerSource.

For signing, Signing.issue binds the ordinary opening to the row
lookup and pack. Equal openings and equal tags therefore give equal
issues. The selected route's selector is none, so the same assertion
holds for Signing.reply. If only equality after filtering by the
domain of successful packs is available, the rejected keys each give
none and the surviving keys reduce to the same bind. For a common
successful key the salt is q.1 by the chosen Reached witness and the
message word is q.2 by the opening equation at the actual desk
message. The latter equation requires the actual opening and is not
an equality of the two reached messages.

The catalog lemma supplies the pack part of IssuedEvidence. Its
opening part still uses the new draw, the winner's acceptance, and
the rejection of every earlier pick on that draw.
