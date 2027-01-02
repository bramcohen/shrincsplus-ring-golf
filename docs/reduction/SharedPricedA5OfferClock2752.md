# Compute the priced offer clock on the paid A5 handoff

The paid physical request already has `Stores.Decoded` fields for its
actual place. `OfferWire.lower` computes a callback packet for a base
place, whose discarded fields are below that row. The same word-by-word
proof applies directly at any place. The packet contains the row's digit,
the packed position shifted by that row, the four operand limbs, and
zero padding. At a root hit the four limbs are those of `rootPair`, by
`root_limbs`. The original request fields persist at the hit because
`fields_safe` covers them. Thus `ReadsRoot` on a physical paid entry
reads `InstalledRows.replies` at that entry's actual place.

A physical lower entry has its packed tree word in `x11`; the existing
`physicalTree` calculation is `upperDigits` for its row. Use
`fixed_inputs` with the entry itself as the reference seed and with
the physical oracle on both sides. For every physical `Builder`, its
`cut` supplies the leaf prologue and built witness required by
`fixed_inputs`. This gives a single input record that is `Loaded` and
has `Source` at each physical builder endpoint.

Given the ideal tree answer table and an atom embedding whose reads
agree with the physical callback oracle on tree atoms of these loaded
inputs, assume the existing model `Good` and absence of its overflow
component. `model_lists` then supplies a catalogue for the same input
record and oracle, together with a prefix relation for the full ordered
root candidates. Taking the first `data.offers` preserves that prefix
relation. `Root.size` gives the length of the priced prefix.

Run the successful A5 handoff with the selector fixing its catalogue
inputs to that record. The report retains its actual judged offers,
physical tape, flag and preserved hit frames. The native predictor now
identifies the common prefix of actual offer answers and the priced
answers read from `InstalledRows.replies`. The successful report flag
implies a populated tag. Hence a priced screened hit gives both the
physical offer bound and equality of physical offer count to ideal
`tries`; a successful overrun implies absence of all priced hits.
The root ordering, query tape, and trial count are attached to the same
installed handoff. Constructing the atom reads and their distributions
on the refined signing cylinder is a separate remaining obligation.
