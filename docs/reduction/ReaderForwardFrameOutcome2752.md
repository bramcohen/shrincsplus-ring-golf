# Forward outcome agreement for a live measured frame

At a live decoded seed, if the actual posterior row's signing digest returns
some value at the frame, the picked place is accepted by that row. By the
definition of posteriorRowWith, accepted is Wins of the actual posterior
source. Under upper true-reply coherence, posteriorWins_mem_shiftedKeep
puts the picked place in the measured keep set.

The agreeing top pair and reference frame word already identify the same
pick for the decoder. Liveness makes the measured row decisions usable,
so membership in keep is the decoder's allowed predicate at that place.
Its isSome equation follows. Both outcomes are either none or the exact
same observed word, so on a successful service digest the actual decoder
returns precisely that digest value.

Thus under true-reply coherence on a live frame, full outcome equality is
equivalent to the reverse reachability implication at the frame's picked
place. The forward equality on a successful digest does not assert that
any decoder success can be realized by a physically reached signature.
