# Choosing one catalog before the compared trial

W21.134 on 26e15596c, following the reached-output instruction for
NoncePanelPrior section 5.7. Fix the ordinary Source s and D. A reached
output consists of a fitting trial w, an agreeing active sign node for
m, success with z and retention at w.place m z. For a fixed q collect
candidate rows from such outputs with q = issuedKey w m z and a
traced receipt l satisfying l.At s w m q z. Use only rows for which
l.Matches row q holds. This keeps an actual output, receipt and all
field provenance for the selected row.

Require a successful pick at the ticket word and mark of s.pair with
the selected place active in s.menu. For an actual receipt use At.word
to rewrite the ticket word, At.roots and selectPhys_some on the paid
selection, then At.place and the Fits equality of kept and active.
Construct a candidate from that receipt by saving its profile, the
restricted saved slots, left and right, bank, nonces, ring, root,
leaves and sibling vector. The read agreement follows by reducing
the saved-slot test and using the retained salt equation and At.salt.

At a ticket choose one candidate if the guard holds and the set is
nonempty. Return none otherwise. At a reached ticket the traced receipt
supplies both tests. Project choice to obtain the selected candidate's
own reached output and traced receipt. Apply the supplied indexed
comparisons to these two actual witnesses at q. This is the second
branch of CatalogProof, whose pack theorem uses projectCompared.
Do not rely on identifying the two witnesses or on any salt selector.

Update DirectData.catalog at member t using this choice on issuedSource
d hb Q t. The latter is unchanged by the update because the source
projects the menu, seed, ordinary hash, raw table, salt and pair.
The installed rows use the newly chosen catalog. No fixed-point
equation on the resulting trial is needed. The traced-receipt producer
and the comparison of the two reached receipts remain premises.
