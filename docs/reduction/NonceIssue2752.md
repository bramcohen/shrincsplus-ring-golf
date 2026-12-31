# From a prior issue to one physical ticket

For 5.8.3 and 5.8.6.3.4, with the opens of ReaderActiveWriter2752
and ReaderInstalledOutput2752 and the installed CappedWriter
programs. Use VerifierRelease, keeping P, xs, y, S, g, r and T
as in writer_at. Write H for the full hash and w for the restricted
Trial Empty, d : Decoded H m. Fix the same panel and tag throughout.
Here is a local sufficient interface for the writer.

~~~lean
theorem writer_of_issued (w : Trial Empty)
    (ag : ∀ i ≤ w.N, real programs w.sk H w.p w.tree i =
      Run w.p w.tree w.x i)
    (small : ∀ i ≤ w.N, w.Agree i)
    (clear : w.Clear) (off : ¬ w.I)
    (present : T (saltOf d,m) = some y)
    (lookup : ∀ z,
      evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z →
      w.kept (w.place m z) →
      opening (config g) r T m = some (issuedKey w m z))
    (bind : ∀ z,
      evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z →
      w.kept (w.place m z) → issuedKey w m z = (saltOf d,y) →
      ∃ a : Sig2752 (profileIndex d.digest),
        some (pack a) = some z ∧ Literals S d.fields a) :
    SameOpening programs w.sk d (Run w.p w.tree w.x w.N).1.2 g r T S
~~~

The literal comparison
in bind is a separate physical input. It can be restricted to
outputs at reached signs by passing the node equation and time
bound from the following proof.

## Proof

Obtain all_active for the restricted hash using small, clear.2.2,
w.fits clear.1 clear.2.1 clear.2.2 and fun h => off (w.hIL h).
Here small follows by scopeWalk at each i from ag and OnDraw as
in NonceScopeAudit. Clear and off are the corresponding premises
of release_choose projected at the fixed usable copy.

Introduce v, its issue membership and the chosen equation. Apply
first_issue at H with ag, getting i < w.N, a sign node, reply
and full evaluation equation. Apply the active result at i with
that node and specialize at the same m, continuation, history and
release flags. This yields z, its restricted evaluation and kept.
To see that v = some z one can use first_issue **again** with
small at the very same membership. Its evaluation identifies v
with the restricted result, by determinism at this message.
The two extracted indices need not coincide.

Expand opening with chosen and present to obtain some (saltOf d,y).
Compare with lookup by Option.some.inj, in the direction from
issuedKey to that pair. Apply bind and retain a. Its packing
equation follows by rewriting the full evaluation to v, then to
some z. For its fields use Literals.fields. The salt equality
must be provided by the output encoding of a. In detail, use
the wire round trip Locate.salt_pack_cast from WirePackSalt

    Signer.IssueWire.wire.salt (pack a) = (a.salt.val : Salt).

Substitute the packing equation inside the first projection of
the issuedKey equation. Expand saltOf. Apply congruence of
ZMod.val, then ZMod.val_natCast and Nat.mod_eq_of_lt on both
sides with the two salt bounds. This supplies the orientation
needed by Literals.fields after symmetry. Equivalently add the
equality of salt values as a conjunct of bind and obtain it
from the actual selected head via the salt calculation in
Physical.writer. The latter implementation avoids a separate
round trip for arbitrary packed data.

## Obtaining lookup

Use the local replyB proof of ReaderMaskPlan2752 at 053469025.
Choose T₀, run, halt and buf by from_result at z. From the same
banked scan retain the index j, past, selection and actual offer.
The final kept proof gives the mask bit by read_pick and inclusion.
Apply Past.winner with these data and the installed cells. Use
Winner.lookup to identify opening with the line and scan answer
at j. The salt in from_offer after rewriting by buf identifies
the first coordinate of issuedKey with that line. For the second
rewrite by this salt and b.frame at j < 2^25, exactly as in
fieldsOfOutput. This calculation precedes the use of Visit there.
Thus lookup needs no assumption about a panel ticket lookup
succeeding. Use the restricted trial hash for this frame rewrite,
since that is the hash in issuedKey. The same opening function
is used by the charged tag via the panel table identification.

## Remaining binding inputs

At the chosen index the actual offer gives a path and a typed
signature, with output and salt as in Physical.writer or
from_offer. Transport along the profile equality for this ticket
before packing. To finish bind one needs Common for the opposite
operands, the upper marks from index 46, lastTip and the four
leaf nonces, and the conditional mate, guard and ring literals
of ReaderWriterFields2752 on the **same** S as Installed.rows.
These compare the verifying signature with the issued one.
A comparison of two issued receipts cannot establish them.
Nor can one use steps_of_tables for this purpose, since its
identity predicate is True. The required endpoint identities
must be retained by the row construction. No equality of the
two signatures has been assumed in obtaining lookup.
