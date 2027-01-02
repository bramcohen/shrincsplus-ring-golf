# Posterior on the physical table

For a table h on the full domain D and raw bank r write H = extend D ∅ h.
Set inverse r h = (UpperWalk.undo r H D).posteriorOrdinary.
Use the following three functions in posteriorKernel.

* live at s is frameLive of inverse r h at s.
* decode at s is decoderP point2752 with quietScan of carryOfTop r h
  and rowDecisions at inverse r h and s.
* observed is observedWords at h.

The first two arguments of the decoder have different roles. The top
pair must be that of the installed table. The endpoint labels used in
rowDecisions must come from the distinguished cells after undoing
placement. No equality between the normalized pairs of h and inverse
r h is used.

The generic posteriorDecodedKernel and posteriorKernel_flat give a
finite decoder with uniform seed marginal. Each decoded slot has
positive mass since it inhabits its own fibre. Thus for every live
slot the final payload component is some fib, and at each key k,
fib applied to k and the decoder output on the observed word returns
that word by posteriorProductWt_live.

For a signing with pair (normalized r H).getD (0,0) and acceptance
given by this inverse-table keep, the signing digest on H at k equals
the decoder output on the observed word whenever live. Both return
none or that word, by expanding the digest and the screened decoder.
Rewrite the top carry using carryOfTop_eq_pair and clean_normalized.
Use signing_isSome_iff_pick and decoder_isSome_iff_pick. For each
pick allowed is equivalent to usability and keep membership, and
usability is the live assumption. Hence the two options agree.
Substituting this into the selector identity yields exact readback
at every frame. The result is for arbitrary menus and does not
identify the signing table with a snapshot reference.
