# Transfer the native offer tape to an agreeing hash

Let (h) be the actual hash and (f) a completed hash agreeing on
the actual finite lower-search request list. The catalogue is
available under (f). To apply catalogue-guided offer and bill
lemmas, transfer the native tape and its decisions to (f) itself.

Start with a logical configuration (c) and (n) seek steps under
(h). Agreement on the (h)-trail implies agreement on the queries
on the first step. In particular it implies agreement on any
queries common to the two versions of that step. The existing
`step_congr` now gives the same first-step query list and next
configuration. The original trail supplies agreement on the
remaining suffix. Induction on (n) gives identical trails and
configurations at time (n). By prefix inclusion, the conclusion
holds at every earlier time as well. There is no assumption that
the second hash already has a seek witness.

For an original `SeekStop`, the same configurations transfer
both the stopped condition and its minimality. The terminal
invariant, link conditions and potential bound use the same
terminal configuration. The permission, length and space
conditions use the same trail and terminal configuration. This
constructs the new `SeekStop` at the original step count.

At a native offer round, apply this argument on the seek part
of the round's reads. The new terminal heap is the old one, so
the identical hit state still realizes the same root hit. The
offer packet is determined by that state. It appears as the
last request of the original round, so its hash value agrees.
The exact new round has the same offer and the same read list.

For a native tape, apply the seek transfer in the miss case.
In the final-offer case transfer one round. For a continued
round, transfer its round and the remaining tape using agreement
on the two sublists. The earlier decline remains a decline
because the root callback uses the same state, paid carry and
offer answer. Terminal acceptance and the full status list
transfer for the same reason. These results preserve the exact
tape and endpoints needed by the price, with no agreement
hypothesis on calls after the observed boundary.
