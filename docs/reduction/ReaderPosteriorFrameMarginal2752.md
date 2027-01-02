# Sum the finite posterior over the observed frame vector

Fix a decoder (d) and let (X) be the finite word set. For an
option (o), put (C_o=|\{v:d(v)=o\}|) and let (u_o(v)) be
`unifFiberWt d o v`. Empty decoder fibres are included. The
already-proved identity
[
 C_o u_o(v)=[d(v)=o]
]
holds even when (C_o=0).

Fix one frame index (k) and all of its candidate words (f_o).
For a particular observed word (w), the posterior row probability
is the product of (u_o(f_o)) over the options other than (d(w)),
multiplied by ([f_{d(w)}=w]). Sum over all (w) in one option
fibre (o). The product over the other options is constant.
There is one contributing word exactly when (d(f_o)=o), giving
[
 [d(f_o)=o]\prod_{p\ne o}u_p(f_p)
   =C_o\prod_p u_p(f_p).
]
The decoder fibres partition (X). Summing over the options yields
(|X|\prod_p u_p(f_p)). After dividing by (|X|), the row
posterior averaged over an independent uniform observed word is the
original product of candidate-word weights.

Apply this independently at every ((\mathrm{Salt},\mathrm{Message}))
frame. The posterior candidate-word weights factor by frame, and
the observed words are a uniform function on the frame indices.
The finite product-sum identity gives
[
 \sum_W \operatorname{posteriorWt}(d,W,F)
  = |X|^{|\mathrm{Salt}\times\mathrm{Message}|}
    \operatorname{sfWeight}(d,F).
]
This is the exact unnormalized form of the finite posterior frame
marginal in the reader kernel. No identification of two decoder
functions is used.

To apply this equality conditionally in the actual reader, the
conditioned physical data must give independent uniform frame words,
and the usable bit and chosen decoder must be constant while those
words vary. The carry half of that constancy is already
`InstalledPosterior.carry_splice`. The paid decisions at the
shifted table require their own frame-independence lemma. If the
live bit or decoder is selected using one of the same observed
words, the fixed-decoder calculation does not justify moving that
selection outside the frame average.
