# Two owner searches with independent digests

The offer query contains the tag, position and two occupied root values.
The owner path read when the offer succeeds depends on bits of the digest.
Equality of place alone does not identify those path bits. Comparing the
two emitted paths would impose an unnecessary equality. Instead certify
each path separately after the common callback decision.

In A5 define Cross x d w y u z a b by the following witnesses.

* A Front x d w y u z a b₀, with arbitrary model partner b₀.
* Another Paid X with X.p = x.p and Front X D W Y U Z A b. Retain
  nextBank .ht0 X.v. No shared digest, message, or row index is required.
* OfferBase a b and b.getMem 0x100008 = a.getMem 0x100008.

Each ordinary Front with its startup bank gives Cross on the diagonal.
The left and right OfferAt proofs and the menu parameters follow
independently from their respective fronts.

## Induction statement

Generalize Live.progress by taking Cross in place of Front. Retain the
left Launch and initial bank. The conclusion is unchanged:

    Progress x h a b

when h = height x.p. This statement concerns the suffix, conditional
on a Boundary and Held. It does not assert that the two first seeks
already satisfy those predicates. Both executions here use x.h.

Keep the same strong induction on Reserve.rank. Descent, full nodes,
fresh returns, off-root matches and restarts use only the boundary
invariants. At a tip the parameters for both sides come from the
separate SearchStart records, and the place of the right OfferAt is
rewritten with X.p = x.p. During bucket traversal strengthen the
second read guarantee on a successful callback to

    ∀ X : Paid, X.p = x.p → OfferReads X (atOffer h v).

Indeed the proof of Evidence.hit obtains a Book, Values and Starts.
These have no digest index. Apply Book.offerReads twice with the
same Starts, first for x and then for X after rewriting the height.
No extra machine steps or reads are needed for this universal claim.

At the callback use Roots.agree with the common OfferBase and Held.
OfferAgreement.step splits the status and veto identically. In the
resume branch use equality at 0x100008 and Held.lp/rp for the copied
position. In the hit branch use the physical half of Front.typed for
x (saved, header, sources and the left next bank). On the model side
take the universal read guarantee at X. Use X's own Prepared, ringFields,
modelFields and the right next bank propagated through isolated and
Held.rh. Rewrite the caller tree using X.p = x.p. Prepared.typed is
polymorphic in the callback hash, so instantiate it with x.h. This
gives both Typed conclusions, even if the selected paths differ.
The existing PairedHit conclusion only records OfferReads for x on
the left. Its right Done and status still use the common caller.
All cost and retry inequalities are unchanged.

This separates the remaining first-seek obligation (establish Both
and Held, with matching labels and headers) from the suffix induction.
Transport to the actual second hash will use agreement on permitted
queries of the model trace.
