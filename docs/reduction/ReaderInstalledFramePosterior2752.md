# The installed frame posterior at its actual decoded slots

At fixed raw table, ordinary table off the frames, and sampled seed,
the live bit and decoder do not vary under a message splice by
`rowDecisions_splice`, `carry_splice` and `carry_shift`.
The frame query map from ((\mathrm{Salt},\mathrm{Message})) to
`msgCoordinates` is a bijection: membership in the image gives
surjectivity and `frame_msg` applied to an equality of queries
recovers both inputs. Thus uniform splice assignments are exactly
uniform frame word vectors. Use `observedWords_splice` to identify
the actual observed words under this reindexing. With the live bit
and decoder held fixed, the installed kernel averaged over these
assignments agrees with the following prior: the same independent
seed, salt, key and auxiliary weights, the original candidate
product `sfWeight` on the live branch, and the constant absent
option on the inactive branch. This is the finite frame sum
applied only after the fixed-decoder hypotheses have been proved.

For the pointwise law, every payload at a decoded slot has strictly
positive kernel weight. In the decoder cardinality identity its
fibre contains the slot itself, and the slot count is positive.
At a live seed the absent candidate option has weight zero, so the
decoded candidate is present. At an inactive seed all present
candidates have weight zero. For a positive live candidate product,
each frame factor at the observed decoder outcome forces its
candidate word to equal the observed original word. Otherwise
that factor, and therefore the whole posterior product, would
be zero. The row obtained by selecting the actual decoder
outcome from the decoded candidate therefore returns the original
frame replies, including exact full words before conversion to
finite indices. This argument is by support, so it does not
merely identify the two frame marginals.

These statements apply to the actual installed posterior kernel.
A service readout that selects a different decoder outcome or adds
a different frame overwrite still needs its own observation
comparison.
